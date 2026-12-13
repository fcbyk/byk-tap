# /// byk-alias
# name = "dy"
# desc = "抖音作品解析下载"
# pip = ["httpx","rich"]
# ///

"""抖音作品解析下载

源仓库: https://github.com/Evil0ctal/Douyin_TikTok_Download_API
作者:   Evil0ctal      (https://github.com/Evil0ctal)
        Johnserf-Seed  (https://github.com/Johnserf-Seed)
许可:   Apache License 2.0

本脚本基于上述源仓库整理合并：抖音 Web 接口层、a_bogus / x-secsdk-web-signature
签名、SM3 实现均来自该仓库（其签名算法由仓库作者逆向分析 bdms.js 与 secsdk 得到），
这里只是把整个工具压进一个文件，便于单文件分发。

用法:
    python dy.py                      # 交互式粘贴链接
    python dy.py <链接/分享文案/作品ID>
    python dy.py --set-cookie         # 用默认程序打开 dy.txt，粘贴并保存浏览器 Cookie（必需）
    python dy.py --show-config
    python dy.py -d ./out <链接>       # -d 只对本次生效，默认存到系统下载目录
    python dy.py -h                   # 查看全部选项

依赖: pip install httpx rich
"""

from __future__ import annotations

import argparse
import asyncio
import hashlib
import os
import random
import re
import secrets
import struct
import subprocess
import sys
import time
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from operator import xor
from pathlib import Path
from types import MappingProxyType
from typing import Any
from urllib.parse import quote, unquote, urlencode

import httpx
from rich.console import Console
from rich.panel import Panel
from rich.progress import Progress
from rich.table import Table

console = Console()

# 随机种子：避免每次启动生成相同的假 msToken
random.seed(int.from_bytes(secrets.token_bytes(16), "big"))

# ==============================================================================
# 接口地址与请求参数
# ==============================================================================

DOUYIN_DOMAIN = "https://www.douyin.com"
POST_DETAIL = f"{DOUYIN_DOMAIN}/aweme/v1/web/aweme/detail/"

# 抖音 Web 客户端标识，平台会拒绝版本号明显落后的请求。
CHANNEL = "channel_pc_web"
VERSION_CODE = "290100"
VERSION_NAME = "29.1.0"
UPDATE_VERSION_CODE = "170400"

# 默认 UA：与 a_bogus 里的屏幕信息（1920x1080 / Win32）保持一致。
DEFAULT_USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"
)
DEFAULT_ACCEPT_LANGUAGE = "zh-CN,zh;q=0.8,zh-TW;q=0.7,zh-HK;q=0.5,en-US;q=0.3,en;q=0.2"
DEFAULT_REFERER = "https://www.douyin.com/"

SCREEN_WIDTH = 1920
SCREEN_HEIGHT = 1080

_ENGINES = {"Chrome": "Blink", "Firefox": "Gecko", "Safari": "WebKit"}


def browser_facts(user_agent: str) -> dict[str, str]:
    """从 User-Agent 推断接口要回传的浏览器/系统字段。"""
    name, version = "Chrome", "130.0.0.0"
    for candidate in ("Chrome", "Firefox", "Safari"):
        match = re.search(rf"{candidate}/([\d.]+)", user_agent)
        if match:
            name, version = candidate, match.group(1)
            break

    if "Windows" in user_agent:
        os_name, os_version, platform = "Windows", "10", "Win32"
    elif "Mac OS X" in user_agent:
        os_name, os_version, platform = "Mac OS X", "10.15.7", "MacIntel"
    else:
        os_name, os_version, platform = "Linux", "", "Linux x86_64"

    return {
        "browser_name": name,
        "browser_version": version,
        "engine_name": _ENGINES.get(name, "Blink"),
        "engine_version": version,
        "os_name": os_name,
        "os_version": os_version,
        "browser_platform": platform,
    }


def base_params(user_agent: str = DEFAULT_USER_AGENT) -> dict[str, str]:
    """所有接口都带的基础参数（msToken 由签名层补充）。"""
    facts = browser_facts(user_agent)
    return {
        "device_platform": "webapp",
        "aid": str(AID),
        "channel": CHANNEL,
        "pc_client_type": "1",
        "version_code": VERSION_CODE,
        "version_name": VERSION_NAME,
        "cookie_enabled": "true",
        "screen_width": str(SCREEN_WIDTH),
        "screen_height": str(SCREEN_HEIGHT),
        "browser_language": "zh-CN",
        "browser_platform": facts["browser_platform"],
        "browser_name": facts["browser_name"],
        "browser_version": facts["browser_version"],
        "browser_online": "true",
        "engine_name": facts["engine_name"],
        "engine_version": facts["engine_version"],
        "os_name": facts["os_name"],
        "os_version": facts["os_version"],
        "cpu_core_num": "12",
        "device_memory": "8",
        "platform": "PC",
        "downlink": "10",
        "effective_type": "4g",
        "round_trip_time": "0",
        "update_version_code": UPDATE_VERSION_CODE,
    }


def content_detail_params(
    *, aweme_id: str, user_agent: str = DEFAULT_USER_AGENT
) -> dict[str, str]:
    """作品详情接口参数。"""
    return {**base_params(user_agent), "aweme_id": str(aweme_id)}


# ==============================================================================
# SM3（GB/T 32905-2016），纯 Python 实现
# ==============================================================================

_MASK = 0xFFFFFFFF

IV = (
    0x7380166F, 0x4914B2B9, 0x172442D7, 0xDA8A0600,
    0xA96F30BC, 0x163138AA, 0xE38DEE4D, 0xB0FB0E4E,
)

_T0 = 0x79CC4519
_T1 = 0x7A879D8A


def _rotl(value: int, bits: int) -> int:
    bits %= 32
    return ((value << bits) & _MASK) | (value >> (32 - bits))


def _ff(index: int, x: int, y: int, z: int) -> int:
    if index < 16:
        return x ^ y ^ z
    return (x & y) | (x & z) | (y & z)


def _gg(index: int, x: int, y: int, z: int) -> int:
    if index < 16:
        return x ^ y ^ z
    return (x & y) | ((~x & _MASK) & z)


def _expand(block: bytes) -> tuple[list[int], list[int]]:
    w = [*struct.unpack(">16I", block), *[0] * 52]
    for j in range(16, 68):
        w3, w13 = w[j - 3], w[j - 13]
        x = w[j - 16] ^ w[j - 9] ^ (((w3 << 15) | (w3 >> 17)) & _MASK)
        # P1(x) = x ^ rotl(x,15) ^ rotl(x,23)
        p1 = x ^ (x << 15) ^ (x >> 17) ^ (x << 23) ^ (x >> 9)
        w[j] = (p1 ^ (w13 << 7) ^ (w13 >> 25) ^ w[j - 6]) & _MASK
    # W'[j] = W[j] ^ W[j+4]
    return w, list(map(xor, w[:64], w[4:]))


def _compress(state: tuple[int, ...], block: bytes) -> tuple[int, ...]:
    w, w1 = _expand(block)
    a, b, c, d, e, f, g, h = state
    for j in range(64):
        t = _T0 if j < 16 else _T1
        ss1 = _rotl((_rotl(a, 12) + e + _rotl(t, j)) & _MASK, 7)
        ss2 = ss1 ^ _rotl(a, 12)
        tt1 = (_ff(j, a, b, c) + d + ss2 + w1[j]) & _MASK
        tt2 = (_gg(j, e, f, g) + h + ss1 + w[j]) & _MASK
        d = c
        c = _rotl(b, 9)
        b = a
        a = tt1
        h = g
        g = _rotl(f, 19)
        f = e
        e = (tt2 ^ _rotl(tt2, 9) ^ _rotl(tt2, 17)) & _MASK
    return tuple((x ^ y) & _MASK for x, y in zip(state, (a, b, c, d, e, f, g, h), strict=True))


def _pad(message: bytes) -> bytes:
    bit_length = len(message) * 8
    padded = message + b"\x80"
    padded += b"\x00" * ((56 - len(padded) % 64) % 64)
    return padded + bit_length.to_bytes(8, "big")


def sm3_hash(message: bytes) -> bytes:
    """返回 32 字节 SM3 摘要。"""
    state = IV
    padded = _pad(message)
    for offset in range(0, len(padded), 64):
        state = _compress(state, padded[offset: offset + 64])
    return b"".join(word.to_bytes(4, "big") for word in state)


def sm3_to_array(data: str | bytes | list[int]) -> list[int]:
    """SM3 摘要转 32 个整数：字符串按 UTF-8，整数列表按原始字节。"""
    if isinstance(data, str):
        raw = data.encode("utf-8")
    elif isinstance(data, bytes):
        raw = data
    else:
        raw = bytes(data)
    return list(sm3_hash(raw))


# ==============================================================================
# A-Bogus（a_bogus 签名）
# ==============================================================================
# 逆向自抖音 bdms.js v1.0.1.19-fix.01：VM 程序可离线解出（base64 → 逐字节 XOR
# → raw DEFLATE），生成器是其中的 fn150。下列常量都与浏览器实拍签名对齐。

#: bdms.js 自带的五个字母表，这里只用到 s4（签名）和 s3（UA 进哈希前）。
ALPHABETS = {
    "s3": "ckdp1h4ZKsUB80/Mfvw36XIgR25+WQAlEi7NLboqYTOPuzmFjJnryx9HVGDaStCe",
    "s4": "Dkdpgh2ZmsQB80/MfvV36XI1R45-WUAlEixNLwoqYTOPuzKFjJnry79HbGcaStCe",
}

#: 查询串 / body 在哈希前追加的固定盐。
SALT = "dhzx"

#: 头部两个明文字节（噪声稀释前），相当于魔数。
HEADER_MAGIC = (3, 82)

#: SDK 版本 "1.0.1.19-fix.01" 解析后实际写入的是 [1,0,1,0]。
SDK_VERSION = (1, 0, 1, 0)

#: RC4 密钥，只有一个字节。
PAYLOAD_KEY = 0xD3

#: 2024-07-24T16:00:00Z，有个字段以「两周」为单位从这里计数。
FORTNIGHT_EPOCH_MS = 1_721_836_800_000

#: 抖音自己的 page_id / aid，必须与查询参数一致。
PAGE_ID = 6241
AID = 6383

#: fn148 把 3 个 body 字节藏进 4 个载体字节的掩码（三掩码按位或等于 0xFF，
#: 所以第 4 字节能原样收回前 3 个字节让出的位，这一层可逆）。
NOISE_MASKS = (0x91, 0x42, 0x2C)
DATA_MASKS = (0x6E, 0xBD, 0xD3)

#: 50 个标量字段在 body 里的固定排列顺序。
FIELD_ORDER = (
    "L34", "L44", "L56", "L61", "L73", "L29", "L70", "L45", "L35", "L49",
    "L38", "L66", "L51", "L68", "L28", "L48", "L64", "L47", "L30", "L71",
    "L26", "L55", "L31", "L69", "L59", "L40", "L62", "L63", "L27", "L72",
    "L41", "L74", "L57", "L52", "L42", "L39", "L33", "L67", "L53", "L43",
    "L65", "L46", "L36", "L24", "L60", "L32", "L79", "L80", "L84", "L85",
)

#: 三条摘要链的「哨兵/偏移/兜底」；写哨兵表示 SDK 自检发现异常，我们永远写真实值。
CANARIES = ((3, 11, 12), (4, 8, 9), (5, 12, 13))


@dataclass(frozen=True, slots=True)
class DigestChain:
    """一条被哈希的输入留在 50 个标量里的三个字节位置。"""

    slots: tuple[str, str, str]
    indices: tuple[int, int]
    canary: tuple[int, int, int]


DIGEST_CHAINS: Mapping[str, DigestChain] = MappingProxyType({
    "query": DigestChain(("L48", "L49", "L51"), (9, 18), CANARIES[0]),
    "body": DigestChain(("L52", "L53", "L55"), (10, 19), CANARIES[1]),
    "user_agent": DigestChain(("L56", "L57", "L59"), (11, 21), CANARIES[2]),
})

#: 未被注入的真实浏览器会报出的自检值。
ENV_FLAGS = 1
DETECT_FLAGS = 14
NR_FLAGS = 0x21
NR_TAG = (0, 0, 0, 0)

#: window.onwheelx._Ax 已安装并被冻结——SDK 自己装上的正常状态。
TRIPWIRE_LOCKED = 3

#: fn149 对「本页已签名次数」的分桶，6 表示不足 140 次，是浏览器的常态。
CALL_BUCKET = 6

#: 一台 1080p Chrome 的几何信息（屏幕 1920x1080 / 可用高 1032 / 视口高 947）。
DEFAULT_BROWSER_INFO = "1920|947|1920|1032|1920|1032|1920|1080|Win32"

#: 由屏幕高度估算任务栏与浏览器自身高度。
_TASKBAR_PX = 48
_CHROME_PX = 85


def build_browser_info(
    *,
    inner_width: int,
    inner_height: int,
    outer_width: int,
    outer_height: int,
    avail_width: int,
    avail_height: int,
    screen_width: int,
    screen_height: int,
    platform: str,
) -> str:
    """拼出签名里原样携带的九段浏览器几何信息，顺序不可变。"""
    return "|".join(
        str(value)
        for value in (
            inner_width,
            inner_height,
            outer_width,
            outer_height,
            avail_width,
            avail_height,
            screen_width,
            screen_height,
            platform,
        )
    )


def browser_info_from_screen(width: int, height: int, platform: str) -> str:
    """由一块屏幕尺寸推导出彼此自洽的四个矩形。"""
    avail_height = max(height - _TASKBAR_PX, 1)
    return build_browser_info(
        inner_width=width,
        inner_height=max(avail_height - _CHROME_PX, 1),
        outer_width=width,
        outer_height=avail_height,
        avail_width=width,
        avail_height=avail_height,
        screen_width=width,
        screen_height=height,
        platform=platform,
    )


def rc4(key: bytes, data: bytes) -> bytes:
    """SDK 版 RC4：S 盒降序初始化、密钥调度用乘法，其余与标准一致。"""
    box = [0] * 256
    for i in range(256):
        box[255 - i] = i
    j = 0
    for i in range(256):
        j = (j * box[i] + j + key[i % len(key)]) % 256
        box[i], box[j] = box[j], box[i]

    out = bytearray(len(data))
    i = j = 0
    for index, byte in enumerate(data):
        i = (i + 1) % 256
        j = (j + box[i]) % 256
        box[i], box[j] = box[j], box[i]
        out[index] = byte ^ box[(box[i] + box[j]) % 256]
    return bytes(out)


def encode_base64(data: bytes, alphabet: str = "s4") -> str:
    """用 SDK 的字母表做 base64，填充规则与标准一致。"""
    table = ALPHABETS[alphabet]
    out: list[str] = []
    for offset in range(0, len(data), 3):
        chunk = data[offset: offset + 3]
        block = int.from_bytes(chunk + b"\x00" * (3 - len(chunk)), "big")
        digits = [(block >> shift) & 0x3F for shift in (18, 12, 6, 0)]
        out.extend(table[digit] for digit in digits[: len(chunk) + 1])
    out.append("=" * ((4 - len(out) % 4) % 4))
    return "".join(out)


def decode_base64(text: str, alphabet: str = "s4") -> bytes:
    """encode_base64 的逆运算，遇到非本字母表字符抛 ValueError。"""
    table = ALPHABETS[alphabet]
    index = {char: value for value, char in enumerate(table)}
    body = text.rstrip("=")
    out = bytearray()
    for offset in range(0, len(body), 4):
        chunk = body[offset: offset + 4]
        block = 0
        for char in chunk:
            try:
                block = (block << 6) | index[char]
            except KeyError:
                raise ValueError(f"not a {alphabet} digit: {char!r}") from None
        block <<= 6 * (4 - len(chunk))
        out.extend(((block >> shift) & 0xFF) for shift in (16, 8, 0)[: len(chunk) - 1])
    return bytes(out)


#: fn143 报告的浏览器家族区间：头部第二噪声字节 = floor(random*40) + base。
_HEADER_NOISE_BANDS = {
    "chrome": 0,
    "firefox": 40,
    "safari": 81,
    "edge": 125,
    "huawei": 170,
    "other": 210,
}

#: fn145 报告 SDK 自检项：位 1/4/5/7 置位是「正常且已冻结」。
_TRIPWIRE_SET = 0xB2
_TRIPWIRE_FREE = 0x4D


def _family_of(user_agent: str) -> str:
    """按 fn143 的判定顺序给出浏览器家族（先判更具体的名字）。"""
    ua = user_agent.lower()
    for name in ("edg", "huawei", "firefox", "chrome", "safari"):
        if name in ua:
            return {"edg": "edge"}.get(name, name)
    return "other"


def _header_noise(user_agent: str, rng: random.Random) -> int:
    """fn143：伪装成噪声的浏览器家族报告。"""
    base = _HEADER_NOISE_BANDS.get(_family_of(user_agent), _HEADER_NOISE_BANDS["other"])
    return (base + int(rng.random() * 40)) & 0xFF


def _probe_noise(rng: random.Random) -> int:
    """fn144：110 以下原样返回，以上强制为奇数。"""
    value = int(rng.random() * 240)
    return value + value % 2 + 1 if value > 109 else value


def _tripwire_noise(rng: random.Random) -> int:
    """fn145：「自检项齐全且已冻结」+ 真噪声。"""
    return (int(rng.random() * 255) & _TRIPWIRE_FREE) | _TRIPWIRE_SET


def _mask_pair(
    pair: tuple[int, int],
    rng: random.Random,
    *,
    low: int | None = None,
    high: int | None = None,
) -> list[int]:
    """把两个字节摊到四个字节，另半字节填噪声（掩码 0xAA / 0x55 交替）。"""
    noise = int(rng.random() * 65535)
    low = noise & 0xFF if low is None else low & 0xFF
    high = (noise >> 8) & 0xFF if high is None else high & 0xFF
    return [
        (low & 0xAA) | (pair[0] & 0x55),
        (low & 0x55) | (pair[0] & 0xAA),
        (high & 0xAA) | (pair[1] & 0x55),
        (high & 0x55) | (pair[1] & 0xAA),
    ]


def _unmask_pair(carrier: bytes) -> tuple[int, int]:
    """_mask_pair 的逆运算。"""
    return (
        (carrier[0] & 0x55) | (carrier[1] & 0xAA),
        (carrier[2] & 0x55) | (carrier[3] & 0xAA),
    )


def _expand_noise(body: bytes, rng: random.Random) -> bytes:
    """3 个 body 字节 + 1 个噪声字节 → 4 个载体字节（可逆）。"""
    out = bytearray()
    for offset in range(0, len(body), 3):
        group = body[offset: offset + 3]
        if len(group) < 3:
            # SDK 的尾部兜底分支；正常 body 长度是三的倍数，走不到这里。
            out.append(group[0])
            if len(group) > 1 and group[1]:
                out.append(group[1])
            continue
        noise = int(rng.random() * 1000) & 0xFF
        out.extend(
            (noise & mask) | (byte & data)
            for mask, data, byte in zip(NOISE_MASKS, DATA_MASKS, group, strict=True)
        )
        out.append(
            (group[0] & NOISE_MASKS[0]) | (group[1] & NOISE_MASKS[1]) | (group[2] & NOISE_MASKS[2])
        )
    return bytes(out)


def _collapse_noise(frame: bytes) -> bytes:
    """_expand_noise 的逆运算。"""
    out = bytearray()
    for offset in range(0, len(frame), 4):
        group = frame[offset: offset + 4]
        if len(group) < 4:
            out.extend(group)
            continue
        out.extend(
            (group[index] & data) | (group[3] & mask)
            for index, (mask, data) in enumerate(zip(NOISE_MASKS, DATA_MASKS, strict=True))
        )
    return bytes(out)


def js_bytes(text: str) -> bytes:
    """按 JS 的规则把字符串转字节：U+0100 以下一字节，以上两字节大端。

    不能换成 UTF-8——中文在 UTF-8 里是三字节，会让几何信息的长度变化，
    而长度参与校验和，整条签名都会失效。
    """
    out = bytearray()
    units = text.encode("utf-16-le")
    for index in range(0, len(units), 2):
        code = units[index] | (units[index + 1] << 8)
        if code & 0xFF00:
            out.append(code >> 8)
        out.append(code & 0xFF)
    return bytes(out)


def _le_bytes(value: int, count: int) -> list[int]:
    """value 的小端字节。"""
    return [(value >> (8 * index)) & 0xFF for index in range(count)]


def canary(digest: Sequence[int], offset: int, sentinel: int, fallback: int) -> int:
    """摘要里第一个不等于 sentinel 的字节。"""
    for byte in digest[offset:]:
        if byte != sentinel:
            return byte
    return fallback


def digest_of(text: str) -> list[int]:
    """SM3(SM3(text + SALT))，32 个整数。"""
    return sm3_to_array(sm3_to_array(text + SALT))


def user_agent_digest(user_agent: str) -> list[int]:
    """UA 链：RC4 → base64 → 单次 SM3，密钥由自检常量拼成。"""
    key = bytes((ENV_FLAGS // 256, ENV_FLAGS % 256, DETECT_FLAGS % 256))
    sealed = rc4(key, bytes(byte & 0xFF for byte in js_bytes(user_agent.strip())))
    return sm3_to_array(encode_base64(sealed, "s3"))


def chain_bytes(chain: DigestChain, digest: Sequence[int]) -> tuple[int, int, int]:
    """某条链贡献的三个字节。"""
    first, second = chain.indices
    return digest[first], digest[second], canary(digest, *chain.canary)


class ABogus:
    """针对一个浏览器身份生成 a_bogus。"""

    def __init__(
        self,
        user_agent: str,
        *,
        browser_info: str = DEFAULT_BROWSER_INFO,
        page_id: int = PAGE_ID,
        aid: int = AID,
        rng: random.Random | None = None,
    ) -> None:
        self.user_agent = user_agent
        self.browser_info = browser_info
        self.page_id = page_id
        self.aid = aid
        self._rng = rng or random.Random()

    def _fields(self, query: str, body: str, now_ms: int) -> dict[str, int]:
        """50 个标量字段。"""
        digests = {
            "query": digest_of(query),
            "body": digest_of(body),
            "user_agent": user_agent_digest(self.user_agent),
        }

        # ink 是 Date.now() - 1，SDK 自己的一致性检查：与时钟差 1ms 才正常。
        ink = now_ms - 1
        fortnights = (now_ms - FORTNIGHT_EPOCH_MS) // (1000 * 60 * 60 * 24 * 14)
        info_bytes = js_bytes(self.browser_info)
        tail_bytes = js_bytes(f"{(now_ms + 3) & 0xFF},")

        fields: dict[str, int] = {
            "L24": 41,
            "L26": fortnights,
            "L27": CALL_BUCKET,
            # 页面初始化后的毫秒数 + 3
            "L28": 3,
            "L35": ENV_FLAGS & 0xFF,
            "L36": (ENV_FLAGS // 256) & 0xFF,
            "L38": NR_FLAGS & 0xFF,
            "L39": (NR_FLAGS >> 8) & 0xFF,
            "L66": TRIPWIRE_LOCKED,
            "L79": len(info_bytes) & 0xFF,
            "L80": (len(info_bytes) >> 8) & 0xFF,
            "L84": len(tail_bytes) & 0xFF,
            "L85": (len(tail_bytes) >> 8) & 0xFF,
        }
        for index, byte in enumerate(_le_bytes(now_ms, 6)):
            fields[f"L{29 + index}"] = byte
        for index, byte in enumerate(_le_bytes(DETECT_FLAGS, 4)):
            fields[f"L{44 + index}"] = byte
        for index, byte in enumerate(NR_TAG):
            fields[f"L{40 + index}"] = byte
        for index, byte in enumerate(_le_bytes(ink, 6)):
            fields[f"L{60 + index}"] = byte
        for index, byte in enumerate(_le_bytes(self.page_id, 4)):
            fields[f"L{67 + index}"] = byte
        for index, byte in enumerate(_le_bytes(self.aid, 4)):
            fields[f"L{71 + index}"] = byte
        for name, chain in DIGEST_CHAINS.items():
            written = chain_bytes(chain, digests[name])
            for slot, value in zip(chain.slots, written, strict=True):
                fields[slot] = value
        return fields

    def get_value(
        self,
        query: str,
        *,
        body: str = "",
        content_type: str = "",
        now_ms: int | None = None,
    ) -> str:
        """算出一个请求的 a_bogus（query 不含 a_bogus 本身）。

        multipart 请求的 body 会被 SDK 在哈希前清空，这里保持一致。
        """
        if "multipart/form-data" in content_type.lower():
            body = ""
        now = now_ms if now_ms is not None else int(time.time() * 1000)
        if now < FORTNIGHT_EPOCH_MS:
            raise ValueError(f"clock is before the a_bogus epoch: {now}")
        fields = self._fields(query, body, now)

        # 4 个噪声字节里有 3 个其实是环境报告，只有版本块低字节是真随机。
        version = _mask_pair(SDK_VERSION[:2], self._rng) + _mask_pair(
            SDK_VERSION[2:],
            self._rng,
            low=_probe_noise(self._rng),
            high=_tripwire_noise(self._rng),
        )

        # 校验和只看版本块与 50 个标量，这让格式自带冗余、可自检。
        checksum = 0
        for byte in version:
            checksum ^= byte
        for name in FIELD_ORDER:
            checksum ^= fields[name]

        body_bytes = bytes(fields[name] for name in FIELD_ORDER)
        body_bytes += js_bytes(self.browser_info)
        body_bytes += js_bytes(f"{(now + 3) & 0xFF},")
        body_bytes += bytes((checksum,))

        header = bytes(
            _mask_pair(HEADER_MAGIC, self._rng, high=_header_noise(self.user_agent, self._rng))
        )
        frame = _expand_noise(body_bytes, self._rng)
        sealed = rc4(bytes((PAYLOAD_KEY,)), bytes(version) + frame)
        return encode_base64(header + sealed, "s4")


def _is_decode_problem(problem: str | None) -> bool:
    """该问题是否意味着「根本不是 a_bogus」。"""
    return problem in frozenset(
        {"alphabet", "length not a multiple of four", "payload too short"}
    )


def structure_error(value: str, *, alphabet: str = "s4") -> str | None:
    """检查 a_bogus 的结构是否合法，返回第一个问题或 None（用于自检/诊断）。"""
    body = value.rstrip("=")
    if not body or "=" in body or not set(body) <= set(ALPHABETS[alphabet]):
        return "alphabet"
    if len(value) % 4:
        return "length not a multiple of four"

    payload = decode_base64(value, alphabet)
    # 头部 4 + 版本块 8 + 50 个标量
    if len(payload) < 80:
        return "payload too short"

    if _unmask_pair(payload[:4]) != HEADER_MAGIC:
        return "header magic"

    plain = rc4(bytes((PAYLOAD_KEY,)), payload[4:])
    version, frame = plain[:8], plain[8:]
    if _unmask_pair(version[:4]) != SDK_VERSION[:2]:
        return "sdk version"
    if _unmask_pair(version[4:8]) != SDK_VERSION[2:]:
        return "sdk version"

    unpacked = _collapse_noise(frame)
    if len(unpacked) < len(FIELD_ORDER) + 1:
        return "frame too short"
    fields = dict(zip(FIELD_ORDER, unpacked, strict=False))

    info_length = fields["L79"] | (fields["L80"] << 8)
    tail_length = fields["L84"] | (fields["L85"] << 8)
    end = len(FIELD_ORDER) + info_length + tail_length
    if end + 1 > len(unpacked):
        return "declared lengths overrun the frame"
    if len(unpacked) - (end + 1) > 2:
        return "declared lengths leave a tail"

    checksum = 0
    for byte in version:
        checksum ^= byte
    for name in FIELD_ORDER:
        checksum ^= fields[name]
    if unpacked[end] != checksum:
        return "checksum"
    return None


def decode(value: str, *, alphabet: str = "s4") -> dict[str, Any]:
    """拆开一个 a_bogus，还原其携带的字段（诊断/测试用，不参与签名）。"""
    problem = structure_error(value, alphabet=alphabet)
    if problem is not None:
        raise ValueError(f"not a well-formed a_bogus: {problem}")

    payload = decode_base64(value, alphabet)
    plain = rc4(bytes((PAYLOAD_KEY,)), payload[4:])
    unpacked = _collapse_noise(plain[8:])
    fields = dict(zip(FIELD_ORDER, unpacked, strict=False))

    def little_endian(first: int, count: int) -> int:
        return sum(fields[f"L{first + index}"] << (8 * index) for index in range(count))

    info_length = fields["L79"] | (fields["L80"] << 8)
    tail_length = fields["L84"] | (fields["L85"] << 8)
    start = len(FIELD_ORDER)
    return {
        "header_magic": _unmask_pair(payload[:4]),
        "sdk_version": _unmask_pair(plain[:4]) + _unmask_pair(plain[4:8]),
        "now_ms": little_endian(29, 6),
        "ink_ms": little_endian(60, 6),
        "page_id": little_endian(67, 4),
        "aid": little_endian(71, 4),
        "env_flags": fields["L35"],
        "detect_flags": little_endian(44, 4),
        "call_bucket": fields["L27"],
        "tripwire": fields["L66"],
        "browser_info": unpacked[start: start + info_length].decode("utf-8", "replace"),
        "tail": unpacked[start + info_length: start + info_length + tail_length].decode(
            "utf-8", "replace"
        ),
        "fields": fields,
    }


# ==============================================================================
# x-secsdk-web-signature 签名
# ==============================================================================
# 算法：sig = md5(f"{uifid}_{timestamp}_{SALT}_{query}")，query 按
# URLSearchParams.toString() 规则序列化。uifid 来自 Cookie（UIFID_TEMP），
# 由抖音页面签发，无法本地生成，所以必须提供浏览器 Cookie。

WEBSIGN_SALT = "A96D855A08C0A9707F8BEF0D9A527E4E"

UIFID_COOKIE_NAMES = ("uifid", "uifid_temp", "uifidtemp", "UIFID", "UIFID_TEMP", "UIFIDTEMP")
VERIFY_FP_COOKIE = "s_v_web_id"
SIGNATURE_PARAM = "x-secsdk-web-signature"
UIFID_PARAM = "uifid"
TIMESTAMP_PARAM = "timestamp"
VERIFY_FP_PARAMS = ("verifyFp", "fp")
EXPIRE_HEADER = "x-secsdk-web-expire"


def pick_uifid(cookies: Mapping[str, str] | None) -> str | None:
    """从 Cookie 里取 visitor id（首个非空值）。"""
    for name in UIFID_COOKIE_NAMES:
        value = (cookies or {}).get(name)
        if value:
            return value
    return None


def encode_pairs(pairs: Iterable[tuple[str, str]]) -> str:
    """按 JS URLSearchParams 的规则序列化（只保留 *-._ 不转义）。"""
    return "&".join(f"{quote(k, safe='*-._')}={quote(v, safe='*-._')}" for k, v in pairs)


def websign(
    pairs: Sequence[tuple[str, str]],
    uifid: str,
    *,
    timestamp: int | None = None,
) -> tuple[str, str, dict[str, str]]:
    """返回 (query, signature, headers)。

    uifid 与 timestamp 也要进签名，所以在这里追加；pairs 里已有 uifid 时保留
    原位置、不重复追加。
    """
    stamp = str(int(time.time() if timestamp is None else timestamp))
    covered = list(pairs)
    if not any(name == UIFID_PARAM for name, _ in covered):
        covered.append((UIFID_PARAM, uifid))
    covered.append((TIMESTAMP_PARAM, stamp))
    query = encode_pairs(covered)
    signature = hashlib.md5(f"{uifid}_{stamp}_{WEBSIGN_SALT}_{query}".encode()).hexdigest()
    headers = {
        UIFID_PARAM: uifid,
        SIGNATURE_PARAM: signature,
        EXPIRE_HEADER: stamp,
    }
    return f"{query}&{SIGNATURE_PARAM}={signature}", signature, headers


# ==============================================================================
# 组合签名：a_bogus + x-secsdk-web-signature
# ==============================================================================

#: 抖音真实 msToken 的长度（去掉 == 后缀前）。
_DOUYIN_MS_TOKEN_LENGTH = 126


def gen_random_str(randomlength: int) -> str:
    """生成长度为 randomlength 的随机串。"""
    base_str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+-"
    return "".join(random.choice(base_str) for _ in range(randomlength))


def gen_false_ms_token() -> str:
    """本地生成的 msToken，平台对大多数接口都接受。"""
    return gen_random_str(_DOUYIN_MS_TOKEN_LENGTH) + "=="


def parse_cookie(cookie: str) -> dict[str, str]:
    """把 Cookie 请求头解析成字典。"""
    jar: dict[str, str] = {}
    for part in (cookie or "").split(";"):
        name, separator, value = part.strip().partition("=")
        if separator and name:
            jar[name.strip()] = value.strip()
    return jar


def _split_pair(part: str) -> tuple[str, str]:
    name, _, value = part.partition("=")
    return unquote(name), unquote(value)


def sign_query(
    url: str,
    params: dict[str, str],
    *,
    user_agent: str = DEFAULT_USER_AGENT,
    cookies: dict[str, str] | None = None,
) -> tuple[str, dict[str, str]]:
    """返回 (带签名的完整 URL, 签名要求的额外请求头)。

    a_bogus 覆盖 urlencode 后的查询串；x-secsdk-web-signature 覆盖解码后按
    URLSearchParams 重新序列化的结果：业务参数 → a_bogus → verifyFp/fp →
    uifid → timestamp。
    """
    jar = cookies or {}
    values = dict(params)
    if not values.get("msToken"):
        values["msToken"] = jar.get("msToken") or gen_false_ms_token()

    query = urlencode(values)
    platform = browser_facts(user_agent)["browser_platform"]
    bogus = ABogus(
        user_agent,
        browser_info=browser_info_from_screen(SCREEN_WIDTH, SCREEN_HEIGHT, platform),
    ).get_value(query)
    query = f"{query}&a_bogus={quote(bogus, safe='')}"

    headers: dict[str, str] = {}
    uifid = pick_uifid(jar)
    if uifid:
        pairs = [_split_pair(part) for part in query.split("&") if part]
        verify_fp = jar.get(VERIFY_FP_COOKIE)
        if verify_fp:
            for name in VERIFY_FP_PARAMS:
                pairs.append((name, verify_fp))
        query, _signature, headers = websign(pairs, uifid)

    return f"{url}?{query}", headers


# ==============================================================================
# 异常
# ==============================================================================


class APIError(Exception):
    """API 异常基类。"""


class APIConnectionError(APIError):
    """与接口建立连接失败。"""


class APIResponseError(APIError):
    """接口返回的响应不符合预期。"""


# ==============================================================================
# Cookie 本地存储
# ==============================================================================
# Cookie 存在脚本同目录的 dy.txt（一行）。

COOKIE_PATH = Path(__file__).resolve().parent / "dy.txt"


def read_cookie() -> str:
    """读取 Cookie，文件不存在时返回空串。"""
    try:
        return COOKIE_PATH.read_text(encoding="utf-8").strip()
    except OSError:
        return ""


def write_cookie(cookie: str) -> None:
    """把 Cookie 写到脚本同目录的 dy.txt。"""
    COOKIE_PATH.write_text(cookie.strip() + "\n", encoding="utf-8")


# ==============================================================================
# 抖音接口请求
# ==============================================================================

#: 平台在缺少 visitor id 时给出的拒绝信息，用来区分「签名没带」和「内容不存在」。
_UIFID_HINTS = ("uifid", "signature", "argus")


def _response_summary(response: httpx.Response) -> str:
    """失败响应的可读摘要：状态码、内容类型、日志 ID 和响应体片段。"""
    body = response.text.strip()
    content_type = response.headers.get("content-type", "未知类型")
    lines = [f"HTTP {response.status_code} · {content_type} · {len(response.content)} 字节"]
    log_id = response.headers.get("x-tt-logid")
    if log_id:
        lines.append(f"x-tt-logid: {log_id}")
    lines.append(f"内容: {body[:300] if body else '（空响应体）'}")
    return "\n".join(lines)


def _failure_hint(response: httpx.Response) -> str:
    """按状态码和响应内容给出下一步动作。"""
    status = response.status_code
    body = response.text.lower()
    if status in (403, 444):
        if any(word in body for word in _UIFID_HINTS):
            return "Cookie 里缺少 UIFID_TEMP / s_v_web_id，或已过期，请重新运行 dy.py --set-cookie"
        return "平台拒绝了请求，通常是风控：换网络或代理、隔几分钟再试"
    if status == 429:
        return "请求太频繁，等一会儿再试"
    if status >= 500:
        return "服务端不可用，多为出口 IP 被风控或抖音侧故障，换网络或代理后重试"
    return ""


class DouyinWebCrawler:
    """抖音作品详情请求。"""

    def __init__(self, cookie: str = ""):
        self.cookie = (cookie or "").strip()
        self.cookies = parse_cookie(self.cookie)
        self.user_agent = DEFAULT_USER_AGENT

    def _headers(self, extra: dict[str, str] | None = None) -> dict[str, str]:
        headers = {
            "Accept-Language": DEFAULT_ACCEPT_LANGUAGE,
            "User-Agent": self.user_agent,
            "Referer": DEFAULT_REFERER,
            "Origin": DOUYIN_DOMAIN,
        }
        if self.cookie:
            headers["Cookie"] = self.cookie
        headers.update(extra or {})
        return headers

    async def _request(
        self,
        endpoint: str,
        params: dict[str, str],
        *,
        method: str = "GET",
        extra_headers: dict[str, str] | None = None,
    ) -> dict:
        """对一个接口发起已签名的请求，返回解析后的 JSON。"""
        signed_url, sign_headers = sign_query(
            endpoint,
            params,
            user_agent=self.user_agent,
            cookies=self.cookies,
        )
        headers = self._headers(sign_headers)
        headers.update(extra_headers or {})

        async with httpx.AsyncClient(timeout=15, follow_redirects=True) as client:
            try:
                response = await client.request(method, signed_url, headers=headers)
            except httpx.RequestError as exc:
                raise APIConnectionError(
                    "连接抖音接口失败，请检查网络环境或代理。链接：{0}，异常：{1}"
                    .format(endpoint, exc)
                ) from exc

        if response.status_code != 200:
            message = "抖音接口请求失败\n" + _response_summary(response)
            hint = _failure_hint(response)
            if hint:
                message += f"\n\n提示：{hint}"
            raise APIResponseError(message)

        try:
            return response.json()
        except ValueError as exc:
            message = "抖音接口没有返回 JSON\n" + _response_summary(response)
            if response.text.strip():
                message += "\n\n提示：返回的是网页内容，大概率是验证页或错误页，换网络或代理后重试"
            else:
                message += "\n\n提示：响应体为空，通常是被风控或边缘节点拦截，换网络或代理后重试"
            raise APIResponseError(message) from exc

    async def fetch_one_video(self, aweme_id: str):
        """获取单个作品数据。"""
        params = content_detail_params(
            aweme_id=aweme_id, user_agent=self.user_agent
        )
        return await self._request(POST_DETAIL, params)


# ==============================================================================
# CLI
# ==============================================================================

#: 解析短链时使用的浏览器标识。
_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
       "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36")

_COOKIE_HELP = (
    "[yellow]抖音作品详情接口已被平台签名保护，必须有浏览器 Cookie 才能访问[/yellow]\n\n"
    "获取方式:\n"
    "  1. 浏览器打开 https://www.douyin.com 并登录（或保持游客状态）\n"
    "  2. F12 → Network → 任选一个请求 → 复制 Request Headers 里的完整 Cookie\n"
    "  3. 运行 python dy.py --set-cookie，会用默认程序打开 dy.txt，\n"
    "     把 Cookie 粘进去保存，回到终端回车即可\n"
    "     （不支持把 Cookie 当命令行参数传入）\n\n"
    "[dim]Cookie 里必须包含 UIFID_TEMP（登录后可能叫 UIFID）和 s_v_web_id，"
    "它们是签名 x-secsdk-web-signature 的输入，无法本地生成[/dim]"
)


#: 终端粘贴时可能混进来的 ANSI 转义序列与控制字符。
_ESCAPE_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z~]|\x1b|[\x00-\x08\x0b\x0c\x0e-\x1f]")


def _normalize_cookie(text: str) -> str:
    """把各种复制来源的 Cookie 文本整理成单行 name=value; ...。"""
    text = _ESCAPE_RE.sub("", text or "").strip().strip('"').strip("'")
    if text.lower().startswith("cookie:"):
        text = text.split(":", 1)[1]
    lines = [line.strip().strip(";") for line in text.splitlines() if line.strip()]
    return "; ".join(line for line in lines if line).strip()


def _open_in_editor(path: Path) -> bool:
    """用系统默认程序打开文件，成功返回 True。"""
    if sys.platform == "win32":
        try:
            os.startfile(path)
            return True
        except OSError:
            return False
    opener = "open" if sys.platform == "darwin" else "xdg-open"
    try:
        subprocess.Popen(
            [opener, str(path)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL
        )
        return True
    except OSError:
        return False


def _edit_cookie_file() -> str:
    """创建并打开 dy.txt，让用户用默认程序粘贴 Cookie，保存后回车读回。"""
    try:
        COOKIE_PATH.touch(exist_ok=True)
    except OSError as exc:
        console.print(f"[red]无法创建 {COOKIE_PATH}：{exc}[/red]")
        return ""

    if _open_in_editor(COOKIE_PATH):
        console.print(
            f"[dim]已打开 {COOKIE_PATH}[/dim]\n"
            "[dim]把完整 Cookie 粘进去保存，然后回到终端回车[/dim]"
        )
    else:
        console.print(
            "[yellow]没能自动打开编辑器，请手动打开这个文件：[/yellow]\n"
            f"[bold cyan]{COOKIE_PATH}[/bold cyan]"
        )

    try:
        input()
    except (EOFError, KeyboardInterrupt):
        print()
        return ""

    cookie = _normalize_cookie(read_cookie())
    if not cookie:
        console.print(f"[red]{COOKIE_PATH} 里没有读到 Cookie[/red]")
    return cookie


def extract_aweme_id(text: str) -> str:
    """从抖音链接或分享文案中提取作品 ID。"""
    patterns = [
        r"video/(\d+)",
        r"note/(\d+)",
        r"modal_id=(\d+)",
        r"[?&]vid=(\d+)",
        r"aweme_id[=:](\d+)",
        r"iesdouyin\.com/share/video/(\d+)",
    ]
    for p in patterns:
        m = re.search(p, text)
        if m:
            return m.group(1)
    return ""


async def resolve_aweme_id(text: str) -> str:
    """把链接、分享文案或作品 ID 统一解析成数字作品 ID。"""
    text = text.strip()
    if text.isdigit():
        return text

    match = re.search(r"https?://\S+", text)
    url = match.group(0) if match else text
    async with httpx.AsyncClient(
        timeout=15, follow_redirects=True, headers={"User-Agent": _UA}
    ) as client:
        try:
            response = await client.get(url)
        except httpx.HTTPError:
            # 网络失败时退回纯文本匹配，至少短链里的 ID 还能用。
            return extract_aweme_id(text)
    return extract_aweme_id(str(response.url)) or extract_aweme_id(text)


def format_duration(ms: int) -> str:
    """毫秒转可读时长。"""
    s = ms // 1000
    m, s = divmod(s, 60)
    return f"{m}:{s:02d}"


def format_count(n: int) -> str:
    """格式化数字。"""
    if n >= 10000:
        return f"{n / 10000:.1f}万"
    return str(n)


def dedup_qualities(bit_rate: list) -> list[dict]:
    """按分辨率去重，每档只保留最高码率。"""
    order = {"4": 0, "1440": 1, "1080": 2, "720": 3, "540": 4}
    label_map = {"4": "4K", "1440": "2K", "1080": "1080p", "720": "720p", "540": "540p"}

    groups: dict[str, dict] = {}
    for br in bit_rate:
        name = br.get("gear_name", "")
        kbps = int(br.get("bit_rate", 0)) // 1000
        addr = br.get("play_addr", {}).get("url_list", [])
        if not addr:
            continue

        m = re.search(r"_(\d+)_?\d*$", name)
        if not m:
            continue
        res = m.group(1)
        if res not in label_map:
            continue

        is_bvc1 = "bvc1" in name.lower()
        if res not in groups or kbps > groups[res]["kbps"]:
            groups[res] = {
                "label": f"{label_map[res]}{' (bvc1)' if is_bvc1 else ''}",
                "url": addr[0].replace("playwm", "play"),
                "kbps": kbps,
            }

    result = []
    for k in sorted(groups, key=lambda x: order.get(x, 99)):
        g = groups[k]
        result.append({"label": f"{g['label']} - {g['kbps']}kbps", "url": g["url"]})
    return result


def _payload_reason(raw: Any) -> str:
    """接口 JSON 自带的拒绝原因（有就拼成缩进文本）。"""
    if raw is None:
        return "\n[dim]接口返回了空内容[/dim]"
    if not isinstance(raw, Mapping):
        return f"\n[dim]返回内容: {raw!r}[/dim]"
    detail = raw.get("filter_detail")
    if isinstance(detail, Mapping):
        detail = detail.get("detail_msg") or detail
    parts = [
        f"[dim]{key}: {value}[/dim]"
        for key, value in (
            ("status_code", raw.get("status_code")),
            ("status_msg", raw.get("status_msg")),
            ("filter_detail", detail),
        )
        if value not in (None, "", 0, {}, [])
    ]
    if not parts:
        return "\n[dim]接口没有返回作品数据，可能作品已删除/私密，或被风控[/dim]"
    return "\n" + "\n".join(parts)


async def parse_video(aweme_id: str, cookie: str = ""):
    """解析单个抖音作品，返回展示与下载所需的数据。"""
    crawler = DouyinWebCrawler(cookie=cookie)
    try:
        raw = await crawler.fetch_one_video(aweme_id)
    except Exception as exc:  # 接口拒绝 / 网络失败时给出可读原因
        console.print(f"[red]{exc}[/red]")
        return None

    detail = raw.get("aweme_detail") if isinstance(raw, dict) else None
    if detail is None:
        console.print(f"[red]没有拿到作品数据[/red]{_payload_reason(raw)}")
        return None

    aweme_type = detail.get("aweme_type", 0)
    desc = detail.get("desc", "无描述")

    author = detail.get("author", {})
    nickname = author.get("nickname", "未知")
    unique_id = author.get("unique_id", "")

    statistics = detail.get("statistics", {})
    digg = statistics.get("digg_count", 0)
    comment = statistics.get("comment_count", 0)
    share = statistics.get("share_count", 0)
    play = statistics.get("play_count", 0)

    video = detail.get("video", {})
    duration = video.get("duration", 0)

    is_image = aweme_type in (2, 68, 150)
    type_name = "图集" if is_image else "视频"

    qualities = []
    if is_image:
        for img in detail.get("images", []):
            urls = img.get("url_list", [])
            if urls:
                qualities.append({"label": "原图", "url": urls[0]})
    else:
        qualities = dedup_qualities(video.get("bit_rate", []))

    cover_list = video.get("origin_cover", {}).get("url_list", [])
    cover = cover_list[0] if cover_list else ""

    return {
        "aweme_id": aweme_id,
        "type": type_name,
        "desc": desc,
        "nickname": nickname,
        "unique_id": unique_id,
        "duration": format_duration(duration) if not is_image else "-",
        "digg": digg,
        "comment": comment,
        "share": share,
        "play": play,
        "cover": cover,
        "qualities": qualities,
        "is_image": is_image,
    }


def default_download_dir() -> Path:
    """系统的下载目录；Windows 下取 Known Folder，其余平台用 ~/Downloads。"""
    if sys.platform == "win32":
        import ctypes
        import uuid
        from ctypes import wintypes

        class _Guid(ctypes.Structure):
            _fields_ = [
                ("Data1", wintypes.DWORD),
                ("Data2", wintypes.WORD),
                ("Data3", wintypes.WORD),
                ("Data4", ctypes.c_ubyte * 8),
            ]

        folder = uuid.UUID("374DE290-123F-4565-9164-39C4925E467B")  # FOLDERID_Downloads
        guid = _Guid(
            folder.time_low,
            folder.time_mid,
            folder.time_hi_version,
            (ctypes.c_ubyte * 8)(*folder.bytes[8:]),
        )
        path_ptr = ctypes.c_wchar_p()
        if ctypes.windll.shell32.SHGetKnownFolderPath(
            ctypes.byref(guid), 0, None, ctypes.byref(path_ptr)
        ) == 0 and path_ptr.value:
            value = path_ptr.value
            ctypes.windll.ole32.CoTaskMemFree(path_ptr)
            return Path(value)
    return Path.home() / "Downloads"


async def download_file(url: str, filepath: Path, desc: str = ""):
    """异步下载文件（CDN 直链不需要 Cookie，带 UA + Referer 即可）。"""
    async with httpx.AsyncClient(timeout=120, follow_redirects=True) as client:
        headers = {
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36",
            "Referer": "https://www.douyin.com/",
        }
        async with client.stream("GET", url, headers=headers) as resp:
            if resp.status_code != 200:
                detail = (await resp.aread())[:200].decode("utf-8", "replace")
                console.print(f"[red]下载失败 HTTP {resp.status_code}: {filepath.name}[/red]"
                              f"\n[dim]{detail}[/dim]")
                return
            total = int(resp.headers.get("content-length", 0))
            filepath.parent.mkdir(parents=True, exist_ok=True)
            with open(filepath, "wb") as f:
                with Progress() as progress:
                    task = progress.add_task(f"[cyan]{desc}[/cyan]", total=total or None)
                    async for chunk in resp.aiter_bytes(1024 * 64):
                        f.write(chunk)
                        progress.update(task, advance=len(chunk))
    console.print(f"[green]已保存: {filepath}[/green]")


def ask_yes_no(question: str, *, default: bool = True) -> bool:
    """终端确认，直接回车取默认值。"""
    suffix = "[Y/n]" if default else "[y/N]"
    while True:
        try:
            answer = input(f"{question} {suffix} ").strip().lower()
        except (EOFError, KeyboardInterrupt):
            print()
            return False
        if not answer:
            return default
        if answer in ("y", "yes"):
            return True
        if answer in ("n", "no"):
            return False


def build_parser() -> argparse.ArgumentParser:
    """命令行参数（argparse 自带 -h/--help）。"""
    parser = argparse.ArgumentParser(
        prog="dy.py",
        usage="dy.py [options] [input_text]",
        description="抖音视频解析下载工具",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=(
            "示例:\n"
            "  python dy.py --set-cookie\n"
            '  python dy.py "https://v.douyin.com/xxxxxx/"\n'
            "  python dy.py -d ./out <链接>\n"
        ),
    )
    parser.add_argument("input_text", nargs="?", help="链接、分享文案或作品 ID")
    parser.add_argument("-n", "--no-download", action="store_true", help="只解析不下载")
    parser.add_argument(
        "--set-cookie",
        action="store_true",
        help="设置抖音 Cookie：创建并用默认程序打开 dy.txt 编辑",
    )
    parser.add_argument(
        "-d", "--download-dir", metavar="DIR", default=None,
        help="指定本次下载目录，默认系统下载目录",
    )
    parser.add_argument("--show-config", action="store_true", help="显示当前配置信息")
    return parser


def run(args: argparse.Namespace) -> None:
    input_text = args.input_text

    # --show-config: 显示当前配置
    if args.show_config:
        cookie = read_cookie()
        table = Table(title="dy 配置", show_header=False)
        table.add_column("Key", style="bold cyan")
        table.add_column("Value")
        if cookie:
            jar = parse_cookie(cookie)
            if jar:
                table.add_row("Cookie", f"[green]已设置（{len(jar)} 项，{len(cookie)} 字符）[/green]")
                has_uifid = pick_uifid(jar) is not None
                table.add_row(
                    "UIFID_TEMP",
                    "[green]已包含[/green]" if has_uifid else "[red]缺失（详情接口会被拒绝）[/red]",
                )
            else:
                table.add_row("Cookie", f"[red]内容无效（{len(cookie)} 字符，没有 name=value）[/red]")
        else:
            table.add_row("Cookie", "[red]未设置[/red]")
        table.add_row("Cookie 文件", str(COOKIE_PATH))
        console.print(table)
        return

    # --set-cookie: 直接编辑 dy.txt，Cookie 不经过命令行也不经过网页
    if args.set_cookie:
        if input_text:
            console.print(
                "[red]不支持在命令行里传 Cookie[/red]（太长，还会进 shell 历史）\n"
                "运行 python dy.py --set-cookie，把 Cookie 写进 dy.txt 即可。"
            )
            return
        cookie_text = _edit_cookie_file()
        if not cookie_text:
            console.print(
                "[yellow]没有读到 Cookie[/yellow]\n"
                "先在 douyin.com 的开发者工具里复制完整 Cookie，再运行 "
                "python dy.py --set-cookie 写入 dy.txt。"
            )
            return
        jar = parse_cookie(cookie_text)
        if not jar:
            console.print("[red]无法解析这份 Cookie（应为 name=value; name=value 的格式）[/red]")
            return
        write_cookie(cookie_text)
        has_uifid = pick_uifid(jar) is not None
        message = (
            f"[green]Cookie 已保存到 {COOKIE_PATH}[/green]\n\n"
            f"共 {len(jar)} 项：{', '.join(list(jar)[:12])}"
            f"{' ...' if len(jar) > 12 else ''}\n\n"
            "现在可以正常使用了:  python dy.py <URL>"
        )
        if not has_uifid:
            message += (
                "\n\n[yellow]注意：这份 Cookie 里没有 UIFID_TEMP / UIFID，"
                "作品详情等被签名保护的接口仍会被平台拒绝。\n"
                "请在已加载过 douyin.com 的浏览器里复制完整 Cookie。[/yellow]"
            )
        console.print(Panel.fit(message))
        return

    # 下载目录：-d 仅本次生效，默认系统下载目录
    dl_dir = Path(args.download_dir).expanduser().resolve() if args.download_dir else default_download_dir()
    try:
        dl_dir.mkdir(parents=True, exist_ok=True)
    except OSError as e:
        console.print(f"[red]无法创建下载目录: {dl_dir}[/red]\n[dim]{e}[/dim]")
        return

    # 详情接口受平台签名保护，签名需要用 Cookie 里的 UIFID_TEMP
    cookie = read_cookie()
    if not cookie:
        console.print(Panel.fit(_COOKIE_HELP))
        return
    if pick_uifid(parse_cookie(cookie)) is None:
        console.print(
            "[yellow]当前 Cookie 里没有 UIFID_TEMP / UIFID，签名接口会被拒绝；"
            "如遇失败请重新运行 dy.py --set-cookie[/yellow]"
        )

    if not input_text:
        console.print("[dim]粘贴抖音链接、分享文案或作品 ID（Ctrl+C 退出）[/dim]")
        try:
            input_text = input()
        except (EOFError, KeyboardInterrupt):
            return
        if not input_text.strip():
            return

    vid = asyncio.run(resolve_aweme_id(input_text))
    if not vid:
        console.print("[red]未能从输入中提取作品 ID，请检查链接或文案[/red]")
        return

    console.print(f"[dim]解析作品: {vid}[/dim]", highlight=False)

    data = asyncio.run(parse_video(vid, cookie=cookie))
    if data is None:
        # 失败原因已在 parse_video 里打印，这里不再重复提示设置 Cookie
        return

    console.print(f"类型：[yellow bold]{data['type']}[/yellow bold]  时长：[yellow]{data['duration']}[/yellow]")
    console.print(f"作者：{data['nickname']} (@{data['unique_id']})", highlight=False)
    console.print(f"描述：{data['desc']}", highlight=False)
    console.print(f"点赞：{format_count(data['digg'])}  评论：{format_count(data['comment'])}  分享：{format_count(data['share'])}", highlight=False)

    qualities = data["qualities"]
    if qualities and not data["is_image"]:
        console.print()
        console.print("[bold green]可下载清晰度:[/bold green]")
        for i, q in enumerate(qualities):
            console.print(f"  [bold]{i + 1}[/bold]  {q['label']}")

    if args.no_download:
        return

    if not qualities:
        console.print("[yellow]无可下载的资源[/yellow]")
        return

    if data["is_image"]:
        should = ask_yes_no(f"\n是否下载这 {len(qualities)} 张图片？", default=True)
        if not should:
            return
        for i, q in enumerate(qualities):
            filepath = dl_dir / f"{vid}_{i + 1}.jpg"
            asyncio.run(download_file(q["url"], filepath, f"图片 {i + 1}/{len(qualities)}"))
    else:
        console.print(f"\n[dim]回车下载最高画质，输入 1-{len(qualities)} 选择清晰度，其他输入则退出[/dim]")
        try:
            choice = input("选择清晰度 [1]: ").strip() or "1"
        except (EOFError, KeyboardInterrupt):
            print()
            return
        try:
            idx = int(choice)
            if idx < 1 or idx > len(qualities):
                raise ValueError
        except ValueError:
            console.print("[dim]已取消下载[/dim]")
            return
        selected = qualities[idx - 1]
        filepath = dl_dir / f"{vid}.mp4"
        asyncio.run(download_file(selected["url"], filepath, f'{selected["label"]}'))


def main(argv: list[str] | None = None) -> None:
    run(build_parser().parse_args(argv))


if __name__ == "__main__":
    main()
