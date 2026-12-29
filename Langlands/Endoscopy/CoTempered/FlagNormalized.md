# Normalization comparison for the rational flag rectangle

`FlagTorus.Frame.Rectangle.comparison` constructs the comparison used
by `Rectangle.mixedFamily` and `Rectangle.atZero` in the diagram of
AGIKMS, Theorem 6.5.1. It uses the fixed pair of maximal and refined
multipliers of `StarFactors` with the same self-dual measure, parameter
representation and inversion fields evaluated at the same lift.

The ambient group is the rational point group of the flag rectangle.
`Series.closedLevi` realizes the Levi as the image of a closed equalizer
inside the closed parabolic. The quotient spaces receive their Borel
structures. The maximal radical is closed, hence locally compact, and
inherits second countability.

At points of the given neighborhood where both multipliers are nonzero,
use the actual lower integral at the parameter on the exponent line.
Its orbit mass and scalar follow from the ordered edge. The lower
source and translated target have the same radical, and the inducing
identification is the identity on the common carrier. Consequently the
two embedding values can be compared directly. `IntegralDiagram.simultaneous`
constructs the chamber coordinates and both integral tests.
`Comparison.ofStandard` passes to the flat tests for continuation.

The construction requires the common reflection geometry, compatible
long images, compact projection and base volume, regularity and cleared
values of the maximal family. On the initial neighborhood it requires
membership in the lower region, the lower regular function fraction
equal to the refined multiplier, and a maximal standard integral with
the given orbit law and normalized value. No arithmetic evaluation of
the ratio at zero is made here.
