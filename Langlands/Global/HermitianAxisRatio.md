# A common projection ratio for rational Hermitian coefficients

`finiteFrameUnit` maps a symmetric rational unit to the finite adelic
algebra. `FrameAxis.projectionMass` measures the inverse evaluation
image of a congruence subgroup in the finite fiber at the rational index
of the axis, taking the result in the reals. Since the subgroup is closed
under inversion, `FrameAxis.orbitMass_eq_projectionMass` identifies this
with the orbit mass in trace coordinates. Here the coordinates of a
rational level are given by `traceLevelTuple_rational`.

Consider a finite dimensional simple rational algebra with involution
and two symmetric unit coefficients. Assume a common compact open
additive lattice giving congruence levels at both coefficients, filtrations
as in `IsFrameFiltrationAt` with common idempotent and half scalar, and
`IsComplementFrameTwist` on the complement. For normalized frame families
with the same two bases and real additive measures,
`IsNormalizedFrameFamily.projection_ratio_eq` proves equality of the middle
to first projection mass ratios. Unpack each continuous finite disintegration
and apply `orbitMass_ratio_eq`. Compactness of the required orbits follows
by evaluation on the compact congruence subgroup.

If the involution is of the second kind and all nonzero elements of the
rational algebra are units, `exists_commonFrameProjectionRatio` produces
one positive real number satisfying `HasFrameProjectionRatio` for both
coefficients. Choose bases and real additive Haar measures in common,
use `exists_normalizedFrameFamily` separately, and apply the ratio equality.
Both masses for the first coefficient are strictly positive by
`IsNormalizedFrameFamily.axis_pos`.
