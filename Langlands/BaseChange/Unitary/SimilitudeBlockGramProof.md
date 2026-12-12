# Gram matrices of block-diagonal frames

`similitudeBlockGramRealization` proves `SimilitudeBlockGramRealization`. An ambient frame whose Gram matrix preserves the standard blocks has the same Gram matrix as a frame that preserves those blocks.

The coefficient involution and antidiagonal reversal act together on the set of blocks. On every two-element orbit, choose one block. The correction that equals the original Gram matrix on the chosen blocks and the identity elsewhere is an invertible block-diagonal matrix. Its adjoint supplies the correction on the opposite blocks. Right multiplication of the original frame by the inverse of this correction leaves a Gram matrix equal to the identity outside the fixed blocks. A fixed block lies in a fixed coefficient field, and within that field it must be the middle block.

In a component with a fixed block, the corrected frame preserves the antidiagonal Hermitian form on the coordinate subspace complementary to that block. Witt extension extends this restriction to a global isometry. Composing with the inverse isometry gives a frame with the same Gram matrix that fixes the complementary subspace. Pairing its columns with the complementary coordinate vectors shows that its entries across the two subspaces vanish. In components with no fixed block the residual Gram matrix is realized by the identity. The component frames together give a block-diagonal frame, and right multiplication by the original correction recovers the original Gram matrix.

The fixed-component argument uses `EpsilonHermitianForm.exists_isometry_extend_of_injective` from `Langlands.LinearAlgebra.EpsilonHermitian.Witt`, the formalization of Witt's extension theorem in W. Scharlau, *Quadratic and Hermitian Forms*, Chapter 7, Theorem 9.5, p. 269.
