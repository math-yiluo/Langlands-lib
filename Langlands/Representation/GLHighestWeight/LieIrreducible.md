# Base change and irreducibility of the Lie span

The Lie span lies in a fixed total-degree component of a polynomial ring in
finitely many variables. Its rational basis `basisPoly` therefore has
`hwDim` elements. The matrix `gram` of the Fischer form on this basis is
invertible by positivity over \(\mathbb Q\). Its inverse computes the
coordinates `coord` by pairing with the basis. This computation survives
extension to any commutative \(\mathbb Q\)-algebra, giving
`linearIndependent_basisPolyS` and `coord_sum`. For a characteristic-zero
field, `span_basisPoly_eq_lieSpan` uses the stability of the extended basis
span under the elementary derivations to identify it with the Lie span
formed over that field.

For `lieSpan_irreducible`, a stable subspace containing `hwPoly` contains the
entire span by its definition. Otherwise the projection to the highest line
vanishes on the subspace, so every element pairs to zero with `hwPoly`.
Adjointness of \(D_Z\) and \(D_{Z^{\mathsf T}}\) makes its Fischer orthogonal
inside the Lie span stable. This orthogonal contains `hwPoly` and hence the
entire Lie span. Invertibility of the extended Gram matrix then forces the
subspace to vanish.
