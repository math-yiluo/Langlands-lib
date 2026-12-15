# Determinant character in compact transfer

For a theta-stable parabolic, `transferAction` restricts the compact Levi action to the noncompact part of the nilradical. Its determinant `transferDeterminant` and the trace `transferTrace` of the corresponding bracket action package the two shifts in `VoganCompactTransfer.IsTransfer`.

The derivative of the determinant at the identity is the trace. The proof differentiates each permutation term in the matrix determinant. In the identity term this sums the diagonal derivatives. For every other permutation, even after removing any one index there is a moved index left, so a zero entry remains in each differentiated product.

The compact inclusion carries the Levi exponential curve to the ambient one because both use the same exponential in the real algebra. In a basis of the noncompact nilradical, extend each coordinate functional to the ambient complex Lie algebra. The derivative of each adjoint coefficient along this curve is then the corresponding bracket coefficient by `hasDerivAt_complexAdjoint_exp_smul_coefficient`. The matrix calculation proves `hasDerivAt_transferDeterminant` for each real compact Levi direction.
