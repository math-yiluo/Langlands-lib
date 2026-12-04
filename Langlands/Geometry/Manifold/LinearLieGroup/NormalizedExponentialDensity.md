# Normalizing an exponential Haar density by a bilinear form

For a nondegenerate real bilinear form on the Lie algebra, its Gram
determinant in a basis is nonzero. A change of basis multiplies the
square root of its absolute value by the absolute determinant of the
basis change. This is also the change in the identity limit of Haar
mass divided by coordinate volume.

The ratio of these two positive quantities therefore gives one
density scale for every basis. The Lean proof uses the congruence
formula for the Gram matrix and the limit in
`IsExpLieAlgebra.exists_expHaarVolumeLimit`. Rescaling Haar by the
reciprocal of the ratio gives `exists_normalizedExponentialHaar`,
with density scale one.

The theorem `eq_of_hasExponentialDensity` proves uniqueness at any
fixed positive scale. Haar uniqueness expresses one measure as a
positive multiple of the other. The two limits in a fixed basis
identify the multiple as one, since the normalized box limit is
positive.
