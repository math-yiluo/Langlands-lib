# Strong regularity of a type D rotation

`StrongRotation t` requires a nonvanishing denominator and at most one self-inverse coordinate of $t$. In the even orthogonal setting the first condition separates the traces $t_i+t_i^{-1}$. The second allows a repeated eigenvalue within one reciprocal pair, either $1$ or $-1$.

`rotation_centralizer_iff` identifies the centralizer in the complex special orthogonal group with the rotations in the given complex chart. The proof uses the following facts.

* By [`rotation_entry`](ProductRealRotation.md), a nonzero entry of a commuting matrix in isotropic coordinates joins two axes with equal eigenvalue. Trace separation therefore keeps every pair invariant.
* Permute the pairs to put the possible exceptional pair last. The same permutation on the two sets of axes commutes with swapping axes, preserving the pairing identity. Simultaneous reindexing of rows and columns preserves the determinant. In this ordering every nonzero entry joins equal grades, since only the two axes of grade zero may have equal eigenvalue within their pair.
* Apply [`realEllipticToral`](RealEllipticToralProof.md) to the reindexed matrix and undo the permutation. [`diagonal_form`](RealEllipticPositionStatement.md) expresses the resulting diagonal isometry in reciprocal pairs. Transport through the complex chart gives a rotation. Conversely all the rotations commute.

`strongRotation_iff_abelian` proves necessity as well among regular rotations. Given two distinct self-inverse coordinates, invert both by a [signed move](ProductRealChartMove.md). The two toggles have combined determinant one and preserve the given coordinates. This centralizer element fails to commute with the rotation having every coordinate equal to $2$, since otherwise injectivity of the rotation map would give $2^{-1}=2$ in $\mathbb C$. Thus the distinction between ordinary and strong regularity matters even for rotations.
