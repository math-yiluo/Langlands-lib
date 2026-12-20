# Partial pairings in the product of block quotients

Fix a tuple of $L^2$ vectors and an index $i$ in a finite product of σ-finite measure spaces. The adjoint `partialBlockPairing` of `l2SeparatedProduct` with all factors except $i$ fixed takes a product-space vector to a vector of the $i$th factor. `partialBlockPairing_inner` computes the resulting inner product by replacing factor $i$ with the test vector.

`pairing_of_discrete_partialBlockPairing` assumes every such contraction of a nonzero vector lies in the discrete part for the corresponding block representation. It finds a separated product with nonzero pairing whose factors each belong to an irreducible subrepresentation. The separation result in `FiniteProductL2SliceSeparation` gives an initial product. Inductively replace one factor at a time. The contracted vector is nonzero, so some irreducible subrepresentation pairs nontrivially with it. Otherwise the closed kernel of its inner product functional contains the discrete part, contradicting the nonzero norm of the vector.

For product quotients, `BlockQuotientMeasure.partialBlockPairing_translate` intertwines translation in the chosen variable with the action of its block group. The proof tests the identity against translates of arbitrary vectors and uses `blockL2Transport_product` and the isometry of right translation.
