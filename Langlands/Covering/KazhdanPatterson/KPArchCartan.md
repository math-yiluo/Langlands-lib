# A shear representative for compact double cosets

For an invertible two by two matrix over a real or complex field, `excess` is the sum of the squared norms of its entries minus two. This is continuous. If the determinant has norm one, the determinant formula, triangle inequality and twice the product bound by a sum of squares give `excess_nonneg`.

`exists_unitary_pair` shows that equal determinant norms and equal excess suffice to write one matrix as a left and right unitary translate of the other. Indeed, $g g^*$ has determinant $|\det g|^2$ and trace $2+\operatorname{excess}(g)$. In size two these determine the characteristic polynomial. Mathlib's Hermitian spectral theorem and `eigenvalues_eq_eigenvalues_iff` then give a unitary conjugacy between the two Gram matrices. After translating one matrix on the left by this unitary, the Gram matrices agree. Multiplying the equality by the inverse and its adjoint gives unitarity of the remaining right factor.

Since the upper shear with parameter $x$ has excess $\|x\|^2$, `exists_shear_pair` gives a shear representative of parameter $\sqrt{\operatorname{excess}(g)}$ for each compact double coset with determinant norm one. This form of the rank-two decomposition is chosen to evaluate spherical tests on upper triangular matrices.
