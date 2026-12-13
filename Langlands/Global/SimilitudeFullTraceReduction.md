# Covolume reduction with the finite masses restored

Multiply the two reference measures of `SimilitudeCovolumeKernelReduction`
by `kernelProductScale`. This defines `fullSpecialUnitaryTraceHaar` and
`fullTwistSpecialUnitaryTraceHaar`. For cylinders with matching local kernel
order masses off the exceptional set, the scale has the finite product
interpretation of `isTamagawaFiniteProduct_kernelProductScale`.

Given compatible counting quotients of the scaled measures with equal
mass, multiply both ambient and quotient measures by the inverse scale.
This preserves compatibility by `IsCompatible.smul_ambient`, since the
scale is positive for a full order. Equality of the total masses is
preserved. The reference measure comparison
`covolume_eq_of_specialUnitaryTrace` now applies.

`unitarySimilitudeInnerTwistCovolume_of_fullSpecialUnitaryTrace` makes this
a sufficient condition for the full similitude statement. It extracts the
stable order from trace compatibility, chooses cylinders with matching
local masses using `exists_finiteTwistTraceCylinders_localKernelOrderMass_eq`,
and applies the comparison using the standard finite basis of the rational
algebra. The existence of the two compatible special unitary quotient
measures with equal total mass is a hypothesis of this reduction.
