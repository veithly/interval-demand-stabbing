"""Minimum-cardinality stabbing with distinct permitted integer points."""

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from typing import Iterable

__all__ = ["ImpossibleInterval", "Interval", "minimum_stabbing_set"]


def _integer(value: int, label: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{label} must be an integer")
    return value


@dataclass(frozen=True, slots=True)
class Interval:
    """A closed interval whose demand counts distinct selected points."""

    left: int
    right: int
    demand: int = 1


class ImpossibleInterval(ValueError):
    """A concrete input interval whose demand exceeds its available points."""

    def __init__(self, index: int, demand: int, available: int) -> None:
        self.index = index
        self.demand = demand
        self.available = available
        super().__init__(f"interval {index} requires {demand} points; only {available} available")


def minimum_stabbing_set(
    allowed: Iterable[int], intervals: Iterable[Interval]
) -> tuple[int, ...]:
    """Return a sorted minimum-size set, or raise ImpossibleInterval."""
    points = sorted({_integer(x, "allowed point") for x in allowed})
    jobs = []
    for j in intervals:
        if not isinstance(j, Interval):
            raise TypeError("intervals must contain Interval instances")
        left = _integer(j.left, "left endpoint")
        right = _integer(j.right, "right endpoint")
        demand = _integer(j.demand, "demand")
        if demand < 0:
            raise ValueError("demand must be nonnegative")
        jobs.append((left, right, demand))

    windows = []
    for idx, (left, right, demand) in enumerate(jobs):
        lo = bisect_left(points, left)
        hi = bisect_right(points, right)
        available = max(0, hi - lo)
        if demand > available:
            raise ImpossibleInterval(idx, demand, available)
        if demand:
            windows.append((right, lo, hi, demand))
    # Sorting ties in any order is valid. Input order is retained for ties.
    windows.sort(key=lambda row: row[0])

    n = len(points)
    # Fenwick tree of selected positions, with 1-based point indices.
    tree = [0] * (n + 1)
    used = bytearray(n)
    # Path-compressed predecessor links, with index 0 as a sentinel.
    parent = list(range(n + 1))

    def selected_prefix(stop: int) -> int:
        total = 0
        while stop:
            total += tree[stop]
            stop -= stop & -stop
        return total

    def predecessor(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for _, lo, hi, demand in windows:
        remaining = demand - (selected_prefix(hi) - selected_prefix(lo))
        for _ in range(max(0, remaining)):
            index = predecessor(hi)
            if index <= lo:
                raise RuntimeError("validated interval lost its available predecessors")
            used[index - 1] = 1
            parent[index] = predecessor(index - 1)
            while index <= n:
                tree[index] += 1
                index += index & -index
    return tuple(x for x, pick in zip(points, used) if pick)
