# Finite diagonal representatives for Kazhdan–Patterson sections

`kpDiagonalFiniteRepresentatives` chooses a finite set of lifts of purely
finite diagonal matrices. Each covered diagonal element is a product of an
element of \(H_k^* \widetilde H_{n,\mathbb A} \widetilde Z_{\mathbb A}\), one
of these representatives, and an element of the prescribed right level
whose archimedean projection is trivial.

The determinant of each block in the singleton Levi is its diagonal unit.
The determinant-power subgroup of this Levi therefore maps into
\(\widetilde H_{n,\mathbb A} \widetilde Z_{\mathbb A}\), and its rational
Levi lifts belong to \(H_k^*\). Apply
`exists_finiteRepresentatives_coveredLevi` to the indicator of the right
level on the covered Levi. A right translation that fixes this indicator
lies in the prescribed level, by evaluation at the identity.

`exists_scalar_kpRationalPowerCenter` gives the scalar action of the left
factor on all sections of the same inducing character. Kazhdan–Patterson,
*Metaplectic forms*, §II.1, gives the two section laws used here. The rational
diagonal factor acts trivially, and the factor in
\(\widetilde H_{n,\mathbb A} \widetilde Z_{\mathbb A}\) acts by the inducing
character times the half modulus.
