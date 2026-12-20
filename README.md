# Interval Demand Stabbing

Find a minimum-size set of **distinct permitted points** that meets a
separate integer demand for each closed interval. The same selected
point can help multiple overlapping intervals. Permitted points may
have holes or be negative, and the demands may exceed one. All points
have the same cost; this does not solve unequal-cost selection or
non-interval constraints.

## Python quick start

    from interval_stabbing import Interval, minimum_stabbing_set

    allowed = [-3, 0, 2, 5, 8, 11]
    jobs = [Interval(2, 8, 2), Interval(-3, 5, 2), Interval(0, 11, 3)]
    assert minimum_stabbing_set(allowed, jobs) == (2, 5, 11)

The function returns the selected points in increasing order. Repeated
allowed points are ignored. Coordinates and demands must be Python
integers, not floats or booleans. Reversed endpoints denote the empty
interval. The function raises ImpossibleInterval for any unsatisfiable
input; its zero-based index, demand and available fields identify a
verifiable obstruction. Python 3.10 or later; no dependencies.

    python -B verify.py

The oracle compares answers with exhaustive subset enumeration (not
another greedy algorithm), tests infeasibility witnesses, and includes
one larger instance with a known lower bound from disjoint intervals.

## Lean proof and smoke test

The Lean implementation works over any linear order and a finite allowed
set. It sorts the jobs itself. Lean is pinned to 4.36.0 and Mathlib to
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with a pinned Lake manifest.

    elan toolchain install leanprover/lean4:v4.36.0
    lake exe cache get
    lake env lean --trust=0 IntervalDemand.lean

The first two commands obtain official dependencies; the final strict
check runs offline after those dependencies are present. Run lake build
to import IntervalDemand in another Lean file in this project.

| Lean theorem (IntervalDemand namespace) | Result |
| --- | --- |
| largest_spec | The selected subset contains exactly the requested number when available and dominates every unselected point in that interval. |
| extend_meets | Adding the rightmost missing points meets the current demand. |
| exchange | A feasible completion can adopt that addition without increasing its size or losing any later demand. |
| greedy_from_feasible | Starting from already fixed points, greedy finds a no-larger feasible completion than any feasible extension. |
| solve_none_iff | Failure is equivalent to one interval having less permitted capacity than its demand. |
| solve_some_optimal | A returned set uses only permitted points, meets every demand and has minimum cardinality. |
| obstruction_impossible | The reported failure rules out every feasible allowed subset. |

The supplied examples include a proof that the overlapping-demand example
has optimal cardinality three, and kernel-verified infeasible and
empty cases. The Lean theorems verify the abstract algorithm; the Python
Fenwick tree and predecessor representation are checked independently
against exact subset search.

## Why the algorithm is exact

Process intervals by increasing right endpoint. If an interval needs
more points, add its rightmost unused permitted points. Consider a
feasible completion of the choices already fixed. There are enough
other points in the current interval to exchange for any newly chosen
points that were missing from that completion. Each replacement moves
right but stays at or below the current right endpoint. If a removed
point lay in a later interval, the new point still satisfies its left
endpoint as well as its right endpoint. Matching the number of replacements
preserves cardinality, and no already fixed point is removed.

The Python code sorts the points and jobs, uses binary search for interval
boundaries, a Fenwick tree for selected counts, and path-compressed
predecessors to skip used points. It never expands all the integers
between permitted inputs.

MIT license.
