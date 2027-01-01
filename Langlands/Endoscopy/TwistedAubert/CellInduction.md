# Lifting sections valued in a coefficient image

`CellMap.induce` constructs the map on smooth sections needed for a
normalized induction into a term of the cut complex. It allows the source
and target shapes to be given by different expressions for the same shape.

After identifying those shapes, write $X$ for the source Levi module,
$\rho$ for the ambient representation and $[y]$ for the Jacquet class of
$y$. Suppose that for each $t$ there is a single $y$ such that $i(t)=[y]$
and
$$
\delta_P^{1/2}(m)\, i(X(m)t)=[\rho(m)y]
$$
for every Levi element $m$, identified with its block diagonal. The
factor on the left is the half-modulus of normalized induction. The action
of $P$ on the right follows from `Transition.inducing_mk` and
`FirstAdjointness.jacquetMk_parabolic` applied to the Levi projection.
This gives a parabolic intertwiner, so `smoothInducedMap` applies $i$
pointwise to the sections.

To prove the image assertion, `lift_range` factors a parabolic intertwiner
through its range. Smoothness descends to the range by taking the open
stabilizer of a preimage. For a section with values in the range,
`injectiveLift` first gives a smooth section taking values in that
subrepresentation. `smoothInductionSurjectivity` then lifts it through
the surjection onto the range. Equality follows by evaluation. For GL the
parabolic is closed, compact open subgroups refine open subgroups, and the
source covariance is smooth by continuity of the Levi projection and
smoothness of the half-character.
