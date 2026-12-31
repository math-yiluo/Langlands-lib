# Initial segments in an alcove closure

Let `v` lie in the closure of the alcove of a regular point `p`. Suppose a
direction `l` leads to another position `v + l` and every depth-zero root
occurring at `v` which is negative on `l` is also negative on `p - v`.
Under the hypotheses on the characteristic, rank and chart used for
opposite occurrence, `Chart.Realizes.ray_inClosure` gives a positive
rational `s` for which `v + s • l` is a position in the same closure.

This geometric step uses local finiteness along a segment. For each of the
finitely many walls meeting `[v, v + l]` but missing `v`, continuity of its
defining coordinate leaves a sufficiently short initial segment on one
side. The finitely many conditions hold simultaneously for small `s`.

The definition of a wall only provides occurrence at some point of that
wall. `Transport.Occurs.of_same_level` passes to any other position with
the same root value by retaining only coordinates with unchanged value.
The position equations ensure that this set of coordinates is stable under
the tame operators. At a wall through `v` the sign hypothesis now applies,
and opposite occurrence gives the positive sign as well. A wall meeting
the segment from `v + s • l` to `p` must therefore contain its first
endpoint, and regularity of `p` rules out a second intersection.
