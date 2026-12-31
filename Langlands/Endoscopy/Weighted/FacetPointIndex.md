# A comparison along a segment with a prescribed incoming direction

This module derives an upper bound for the additional cost of imposing
a point fixer after two earlier points on the same line have already
been fixed. The result `Chart.Realizes.fixer_relIndex_bound` assumes the
local comparison `FixerStepBoundStatement`.

`integral_displacement` combines `Chart.Realizes.exists_direction_sub`
with denominator clearing in `SpecialTame.exists_int_multiple`. Thus the
lattice index factorization in `FacetLatticeSegment` applies to every
segment of positions. Its use of the cocharacter only involves the signs
of the root displacements.

For the upper bound, subdivide using `NoCrossing.segment_induction`.
At a cut \(z\) of the segment from \(x\) to \(y\), keep a position \(p\)
preceding \(x\). The index of imposing \(K_y\) on \(J=K_x\cap K_p\)
is bounded by that of imposing both \(K_z\) and \(K_y\). Factor the latter
as the cost of \(K_z\) on \(J\) followed by the cost of \(K_y\) on
\(K_z\cap J\). The second cost is bounded by the one on \(K_z\cap K_p\).
Both factors now admit induction, and their lattice bounds multiply to
the required index. Compact openness of the full fixers ensures that the
indices in the monotonicity arguments are finite.

Independently of the group bound, `lattice_zero_le_of_sameAlcove` gives
depth-zero lattice inclusion for two points in one alcove. On each grid
step any obstructing root coefficient would give a wall through the
starting point by `root_bound_step` and `Chart.Realizes.leading_range`.
The subsegments of a wall-free segment remain wall-free by convexity.
