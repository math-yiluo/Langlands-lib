# The common index set for exceptional Jordan and elliptic terms

For a model of an infinite place $w$ of $K$, `exceptionalScalars` is
the set of $a\in K^\times$ whose image in $K_w$ is a nonsquare. Assume
$n>0$ is even and $K$ contains a primitive $n$th root of unity.
`exceptionalScalars_nonpower` identifies this condition with the absence
of a local $n$th root. Indeed, an even power is a square, and in the
absence of an $n$th root `jordan_nonpower_real` gives $n=2$ and $w$ real.
The set is therefore empty if $n\ne 2$ or $w$ is complex.

In degree two `good_jordanElement_two` shows that the rational lift of
every Jordan element is good. Its projected centralizer commutes with
the shear of parameter one. The Jordan coordinates show that the
determinant is a square, so the lifted scalar commutes with every lift
of a centralizer element by `jordanScalarSymbol_det_power`. The shear
has a good lift by the power-scalar case applied at one. These two
commutations give the assertion for their product.

`exceptional_elliptic_hasSum` sums the ordinary regular terms of
`traceZeroClass a` over this fixed index set. It recovers the finite sum
over `locallyEllipticParameters`. A local nonsquare is a global
nonsquare, and outside the ordinary support the geometric term vanishes
because the test vanishes on the orbit.

`exceptional_mellin_hasSum` sums the twisted `jordanMellinValue` of the
compact average over the same set and obtains `jordanMellinConstant` for
an anti-genuine covering test. Goodness reduces the support check to
membership of the Jordan class in the covering support. Outside this
support the test vanishes on idèles since the twist has norm one, and
continuity and `denseRange_idele_val` give vanishing on all adèles. The
Mellin integrals and their limit are then zero. The two formulas give
common indices without identifying the two summands.
