# Matrix algebras with prescribed zero entries

Let \(I\) be a finite index set, \(E\) an algebra over a commutative ring \(R\), and \(p\) a reflexive and transitive relation on \(I\). The matrices \(x\) with \(x_{ij}=0\) whenever \(p(i,j)\) fails form a subalgebra. Reflexivity gives the diagonal entries of the identity. Transitivity ensures that every summand of \((xy)_{ij}\) vanishes when \(p(i,j)\) fails.

The allowed entries identify the underlying module with a product of copies of \(E\). Retaining these entries gives a linear retraction of the inclusion in all matrices. A finite basis of \(E\) gives a basis of the subalgebra, with one copy of the coefficient basis at each allowed entry. Relations defined by the equality of block labels or by the order of row and column indices give the block-diagonal and upper-triangular cases.

`Langlands.MatrixPattern.baseChangeEquiv` identifies the same algebra after scalar extension to \(S\) with the matrices of the same pattern over \(S\otimes_R E\). The underlying linear equivalence uses `TensorProduct.piRight` on the allowed entries. The entry formula on a pure tensor is \(s\otimes x_{ij}\). The finite-sum formula for matrix multiplication verifies that this linear equivalence respects multiplication.
