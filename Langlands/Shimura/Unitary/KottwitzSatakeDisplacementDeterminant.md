# Regular torus displacement determinant

The strict upper skew space over `PadicAlgCl p` has one free entry for each pair \(k<l\) in the selected complex embedding over each real place of \(E\). The coordinates in the conjugate embedding are the negatives of the reverse transposes. The equivalence `upperSkewGeometricCoordinates` follows from this description and the geometric chart's matrix decomposition.

Suppose \(t\) has diagonal entries \(a_{i,k}\) at the geometric embedding \(i\). In `embedding_det_upperSkewDisplacement`, scalar extension along \(e\) identifies the strict upper skew space with the geometric one. In the free coordinates, \(X\mapsto X-t^{-1}Xt\) multiplies the \((i,k,l)\) entry by \(1-a_{i,l}/a_{i,k}\). Conjugacy invariance and scalar extension of the determinant give the product of those factors over the free coordinates.

For regular \(t\), `det_gradedUpperSkewDisplacementEquiv` identifies the determinant used in the Haar scaling formula with the determinant on the strict upper skew space. The superdiagonal grading intertwines the displacement on the strict upper skew space with its product over the superdiagonal spaces. This gives the chart-specific determinant in the regular torus comparison of Cartier, *Representations of \(p\)-adic groups: a survey*, §4.2 (B), printed pp. 147–148.
