# Compactness of the normalized Harris adelic quotient

Module `Langlands.Shimura.Unitary.HarrisNormalizedAdelicQuotient`.

The continuous homomorphism `normalizedAdelicProjection` sends a real
similitude \(x\) to \(x/\sqrt{|\nu(x)|}\) and keeps the finite adelic
component. It uses the second factor of `KottwitzReal.splitCentreContinuousEquiv`
at infinity. The target real group has multiplier of absolute value one, and
the projection preserves the sign of \(\nu(x)\). The projection is surjective
because it restricts to the identity on the normalized real group and the
finite adelic group. Its composite with the rational diagonal is
`normalizedRationalDiagonal`, the map `KottwitzGlobal.rationalPoint` with target
the product of the normalized real group and the finite adelic group.

`HarrisNormalizedAdelicCompactnessStatement` asserts that for a division
datum the left quotient of the projected group by the image of this rational
diagonal is compact. In `compactSpace_harrisNormalizedAdelicQuotient`, the
compact source comes from `compactScalarAndUnitaryQuotients` for the
given signature charts. To descend the projection to that source quotient,
the proof evaluates the defining character condition for the positive real
subgroup of \(\mathbb G_m\) at the identity character. The resulting idele has
a positive real component and finite component one. Naturality of affine
points for the scalar torus sends it to the corresponding positive real
scalar of the similitude group with finite component one. Normalization
sends this point to the identity. Rational points map to the image of the
normalized rational diagonal. The projection therefore descends to a
continuous surjection of left quotients, and compactness follows.
