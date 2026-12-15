# Removing the positive centre in rank two

For an invertible two-by-two matrix over a real or complex field, `KPArchRadial.radius` is the positive square root of the ordinary norm of the determinant. The homomorphism `project` divides the matrix by this real scalar. The radius is multiplicative by the determinant formula. Scaling both rows shows that the resulting determinant has norm one. The map fixes that locus and is therefore idempotent. Smoothness follows from the polynomial determinant formula in the matrix entries, smoothness of norm away from zero, and smoothness of the positive square root and reciprocal. The inclusion of the units into the matrix algebra is an open embedding.

The local function `height` is

$$H(g)=\log\frac{\|\det g\|}{\|g_{10}\|^2+\|g_{11}\|^2}.$$

This expression is motivated by upper triangular matrices, where it is the logarithm of the ratio of the two diagonal norms. It uses the ordinary complex norm at a complex place. Invertibility forces the bottom row to be nonzero, so the expression is continuous. Scaling by the inverse radius multiplies the denominator by the inverse determinant norm, which gives `height_project`. Left multiplication by `shift t`, the diagonal matrix with entries $e^t,1$, preserves the bottom row and multiplies the determinant norm by $e^t$. Thus the height increases by $t$. For a unitary matrix, the determinant has norm one and the last diagonal entry of the product with the adjoint gives squared last-row length one. This proves `height_unitary`.
