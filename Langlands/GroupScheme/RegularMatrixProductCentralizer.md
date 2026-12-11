# Centralizers of regular diagonal points in products of general linear groups

`RegularDiagonalProductCentralizerStatement` concerns a point of
\(\prod_{i\in I}\mathrm{GL}_n \times \mathbb G_m\) over a field. In the matrix
coordinates of each factor, the point is diagonal and the differences between
distinct diagonal positions are units in the global sections of the base.
Under these hypotheses, any group scheme representing the point centralizer is
a split torus.

The proof uses `GeneralLinearProduct.pointsEquiv` on an arbitrary test scheme.
Pullback preserves the invertibility of each difference. If a matrix commutes
with the pulled-back diagonal matrix, its entry in position \((a,b)\) is
annihilated by the difference between the diagonal entries in positions \(a\)
and \(b\). Thus every off-diagonal entry is zero. Conversely, diagonal matrices
commute, and the coordinate in \(\mathbb G_m\) is unrestricted.

`GeneralLinear.diagUnits` recovers the family of units from each invertible
diagonal matrix. The resulting equivalence of groups of points commutes with
pullback because the diagonal matrix construction commutes with ring maps.
Using `isoOfPoints`, the proof identifies the representative with the split
torus indexed by one coordinate for each matrix diagonal position and one
coordinate for the scalar factor.
