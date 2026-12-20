"""Independent literal subset oracle for interval-demand stabbing."""
from itertools import combinations, combinations_with_replacement
import json
from random import Random

from interval_stabbing import ImpossibleInterval, Interval, minimum_stabbing_set

report = {"exhaustive_pairs": 0, "exhaustive_triples": 0, "random_instances": 0,
          "literal_subsets_visited": 0, "feasible_instances": 0, "infeasible_instances": 0,
          "large_disjoint_jobs": 0, "large_allowed_points": 0, "coordinate_bits": 0}


def check(points, jobs):
    universe = sorted(set(points))
    subsets = (s for k in range(len(universe) + 1) for s in combinations(universe, k))
    expected = None
    for s in subsets:
        report["literal_subsets_visited"] += 1
        if all(sum(j.left <= p <= j.right for p in s) >= j.demand for j in jobs):
            expected = len(s)
            break
    try:
        result = minimum_stabbing_set(iter(points), iter(jobs))
    except ImpossibleInterval as e:
        assert expected is None
        failed = jobs[e.index]
        assert e.demand == failed.demand > e.available
        assert e.available == sum(failed.left <= p <= failed.right for p in universe)
        report["infeasible_instances"] += 1
    else:
        assert expected is not None and len(result) == expected
        assert tuple(sorted(set(result))) == result and set(result) <= set(universe)
        assert all(sum(j.left <= p <= j.right for p in result) >= j.demand for j in jobs)
        report["feasible_instances"] += 1


allowed = (-4, -1, 2, 5, 9)
endpoints = (-6, -4, -1, 2, 5, 9, 12)
jobs = [Interval(a, b, k) for a, b in combinations_with_replacement(endpoints, 2)
        for k in range(4)]
for a, b in combinations_with_replacement(jobs, 2):
    check(allowed, [b, a])
    report["exhaustive_pairs"] += 1

# Tight neighboring intervals and positively demanded overlaps.
sparse = [Interval(a, b, k) for a, b in ((-6, -1), (-4, 2), (-1, 5), (2, 9),
                                        (5, 12), (-6, 5), (-1, 12), (2, 2))
          for k in (1, 2, 3)]
for a, b, c in combinations_with_replacement(sparse, 3):
    check(allowed, [c, a, b])
    report["exhaustive_triples"] += 1

rng = Random(906550)
for k in range(1800):
    allowed = [rng.randint(-15, 15) for _ in range(rng.randrange(9))]
    jobs = [Interval(rng.randint(-17, 17), rng.randint(-17, 17), rng.randrange(5))
            for _ in range(rng.randrange(8))]
    if k % 2:
        jobs = [Interval(min(j.left, j.right), max(j.left, j.right), j.demand) for j in jobs]
    if k % 3:
        jobs = [Interval(j.left, j.right, min(j.demand, sum(j.left <= a <= j.right
                                                          for a in set(allowed))))
                for j in jobs]
    check(allowed, jobs)
    report["random_instances"] += 1

# Independent lower bound here: disjoint jobs need two points each.
# Highest-coordinate scale tests exact signed integer ordering.
n = 2500
scale = 1 << 4211
allowed = [a * scale + i for a in range(-n, 0) for i in (0, 3, 11)]
jobs = [Interval(a * scale, a * scale + 11, 2) for a in range(-n, 0)]
rng.shuffle(jobs)
jobs.append(Interval(allowed[0], allowed[-1], 2*n))
expected = tuple(a * scale + i for a in range(-n, 0) for i in (3, 11))
assert minimum_stabbing_set(reversed(allowed), jobs) == expected
report["large_disjoint_jobs"] = n
report["large_allowed_points"] = len(allowed)
report["coordinate_bits"] = abs(allowed[0]).bit_length()

for pts, js, error in [([False], [], TypeError), ([1], [Interval(0, 2, -1)], ValueError),
                        ([1], [Interval(0.5, 2, 1)], TypeError), ([], [(0, 1)], TypeError)]:
    try:
        minimum_stabbing_set(pts, js)
    except error:
        pass
    else:
        raise AssertionError("invalid input accepted")

print(json.dumps(report, sort_keys=True, indent=2))
