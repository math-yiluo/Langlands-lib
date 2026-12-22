# Vanishing on split orbits of equal modulus

`HasEqualModulusSplit` describes a regular split matrix in the real or complex model whose two eigenvalues have the same norm. The eigenvalues of a split trace-zero matrix are negatives of one another. For a rational regular matrix of trace zero, `model_complex_equalModulus` and `model_real_equalModulus` apply at a complex place and at a real place of negative determinant, respectively.

`signed_equalModulus_orbit` extends the shear cancellation of `KPArchJointCancellation` to such orbits. Assume the signed pair has zero combined spectral mass at the chosen place. Fix any complementary archimedean coordinates, any translate by the positive scalar section, and a regular right-invariant measure on the local centralizer quotient. The resulting local orbital integral of `signedJointSource` is zero.

The argument uses the spherical profile after translation. On a normalized triangular line with diagonal entries of equal modulus, the radius is the common modulus times the dilation factor. The excess depends only on the shear variable. A repeated diagonal entry of that radius thus gives exactly the same profile for every shear. The repeated-entry integral vanishes by `fullAverage_signed_shear`. The split Weyl formula `split_power_orbital` at exponent one then gives the assertion, since distinct eigenvalues give a nonzero Weyl factor.
