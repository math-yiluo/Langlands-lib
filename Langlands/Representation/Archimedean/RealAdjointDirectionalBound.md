# Uniform bounds from estimates in nonnilpotent directions

`HasRealAdjointDirectionalBound f y` asks for a common upper bound for
$f(z+t x)$ at regular arguments, for $x$ near $y$, real $t$ near zero,
and central $z$ near zero. The neighborhood is in the product topology,
so the three parameters may vary independently.

For a real Lie algebra with central radical, suppose that an adjoint flow
invariant function is bounded above near zero on the center and has this
directional bound at every point with nonnilpotent adjoint action. Then
`IsRealAdjointFlowInvariant.bounded_of_directional` gives a uniform bound
on regular points near zero.

Indeed, the compact set of derived directions of `RealAdjointCompactDirections`
consists entirely of points with nonnilpotent adjoint action. Compact induction
gives a common bound on this set for all sufficiently small scales and central
translates. At a union of two sets, take the maximum of the bounds and intersect
the two parameter neighborhoods.

The Casimir projection and its complementary projection split a small argument
into a small derived vector and a small central translate. When the derived
vector vanishes, use the bound on the center. Otherwise the derived vector
is regular since adding a central vector preserves the discriminant. Replace
it by a positive multiple of a compact direction with the same discriminant
and the same translated function value. The scale is at most twice the norm
of the derived vector, so the common directional estimate applies.
