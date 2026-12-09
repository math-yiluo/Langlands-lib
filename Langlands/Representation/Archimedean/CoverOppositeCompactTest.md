# First compact derivatives control the local opposite-chart test

`coverCompactRightDerivative` packages a first derivative along a lifted
compact one-parameter subgroup as a continuous map. The derivative
witnesses of `IsSmoothAlong` give its continuity. The one-variable mean
value inequality bounds the section difference along that subgroup by
the supremum norm of the derivative times the absolute time parameter.
The triangle inequality along the ordered product gives
`norm_sub_coverCompactOneParameterProduct_le`.

For a minimal parabolic pair, compose the local coordinates from
`CoverCompactProductCoordinates` at the identity with the base
exponential on the opposite Lie subspace. This map is smooth at zero
and vanishes there. Its local Lipschitz bound and the product estimate
give `exists_norm_coverCompactSection_opposite_sub_le`. On a fixed ball,
the difference between the compact test at the opposite compact factor
and its identity value is bounded by \(C\|Y\|\) times a sum of first
compact derivative supremum norms. The ball, constant and directions
are independent of the test.

This supplies local derivative control for the contracting translate
argument of Bernstein–Krötz, [*Smooth Fréchet globalizations of
Harish-Chandra modules*](https://arxiv.org/abs/0812.1684), §12.1.4.
