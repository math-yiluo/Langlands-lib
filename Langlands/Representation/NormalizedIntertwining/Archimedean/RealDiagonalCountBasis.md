# Weight bases on fixed-count coefficient modules

`RealDiagonalWeightBounds` collects integrality, the coordinate bounds $[-m,m]$, the upper bound $D$ on the sum of negative parts, and the trace identity $\sum_j w_j=P-D$. The pair of counts is $(P,D)$. `RealDiagonalWeightBasis` asks for a finite basis of a real general linear pair module on which each complex diagonal in the specified paired coordinates acts by the corresponding weight, with these bounds for every basis index.

`realDiagonalCountBasis` proves this property for `realDiagonalCountModule` for every block, every pair of counts and every involution on the block coordinates. The result allows an empty basis.

First restrict the ambient basis to the indices with the two specified counts. Linear independence gives a basis of their span, which is `realDiagonalCountSpace`. The complex change to paired coordinates on the block preserves this span by `realDiagonalCountSpace_complex` since both it and its inverse are block diagonal. Its restriction is injective, hence an automorphism by finite dimensionality. Transporting the basis through it gives the vectors of `RealDiagonalCountFlow` under the subspace inclusion.

The formula `realDiagonalCountModule_action` identifies the restricted action with the embedded Lie action on these vectors. Apply `realDiagonalCountAction` for the eigenvalues and `realDiagonalCountWeights` for the inequalities and trace. Integrality follows by expressing each occurrence difference as the cast of a difference of integer sums of indicators.
