# Orthonormal bases of finite Hermitian spaces

A nondegenerate Hermitian form over a quadratic extension of finite
fields admits an orthonormal basis in every characteristic.
`exists_orthonormalBasis` applies the orthogonal basis construction in
`HermitianNondegenerateCoordinates` and rescales each basis vector.
Every nonzero diagonal entry lies in the base field because conjugation
fixes it. Surjectivity of the finite-field norm on units provides a
scalar whose norm is the inverse of that entry.

`algebraMap_norm_eq_bar_mul` uses the Galois formula for the field norm
and the two-element automorphism group of a separable quadratic
extension. `normOneEquiv` identifies the vectors of self-pairing one
with the vectors counted by `FiniteHermitianNormCount`. In orthonormal
coordinates the self-pairing is the sum of the coordinate norms mapped
into the extension field.
