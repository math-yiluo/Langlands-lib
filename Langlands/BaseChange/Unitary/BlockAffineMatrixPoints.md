# Matrix coordinates on affine tests

`AdjointPattern.affineMatrixPoints` writes points over an algebra $S$ of the pattern similitude group in the matrix algebra with coefficient rings $S\otimes_R E_w$. It first applies `SchemeModel.affinePointsEquiv` and then distributes scalar extension across the pattern algebra with `piBaseChangeEquiv`.

The comparison with `matrixPoints` on the spectrum of $S$ is entrywise. `Corepresented.map_affineSectionsIso_pointsEquiv` transports the similitude by the isomorphism from global sections back to $S$. Tensor induction in `entry_change` shows that this applies `entryEquiv` to each matrix entry. The multiplier is transported by the section isomorphism itself. The same calculation gives `affineMatrixPoints_change` for arbitrary coefficient maps.

Since these isomorphisms preserve and reflect zero and one, the support test for an inclusion and the test for the kernel of the diagonal projection in `BlockSimilitudePoints` apply directly in the affine coordinates. In particular, membership in this kernel requires both a trivial multiplier and unit diagonal entries.
