# Algebraic tests for the standard intertwining integral

For a fixed source function \(f\) and evaluation point \(g\), both
\(f\) and the vector representing the integral have open stabilizers,
the first in the ambient group and the second in the source Levi. With
\(w\) the Weyl representative, take the preimage of the stabilizer of
\(f\) under the continuous map \(k\mapsto g^{-1}wkw^{-1}g\) from the
source Levi to the ambient group. It is an open subset of the source Levi
containing the identity. Intersect it with the stabilizer of the
representing vector and the subgroup where every Levi determinant has
norm one. The compact open subgroup basis of the source Levi supplies a
compact open subgroup inside that intersection.

The source parabolic covariance formula reduces to the inducing action
on this subgroup because its half-modulus is one. Weyl conjugation
permutes the Levi factors. The induced action on inversion coordinates
has the same effect on the integrand as the source Levi action, using
right invariance of the source function. The coordinate action
preserves the product measure. Applying
`SmoothWeakIntegral.HasIntegral.apply_of_compact_equivariance` then
gives the scalar formula for every algebraic test with integrable
scalar integrand.
