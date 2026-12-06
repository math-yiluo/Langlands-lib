# Complex scalar normalization under singleton refinement

The singleton refinement replaces each complex block parameter list by its individual characters at the corresponding coordinates. The two scalar factors in the normalized intertwining operator agree with their refined counterparts at the refined spectral parameter. [Mœglin–Waldspurger, §I.1, p. 607](https://www.numdam.org/articles/10.24033/asens.1595/)

The singleton permutation preserves the order of coordinates within a block and transports entire blocks to their permuted positions. The inversions in the refinement therefore consist of all pairs of coordinates over each inverted block pair. `prod_singletonPermutation_inversions` expresses this correspondence as a reindexing of products.

For complex blocks the pair parameters are all products of one character from the first list and one from the dual of the second list. The local reciprocal L-factor and the epsilon factor multiply over these character products. Applying the reindexing to both scalar factors gives `normalizingNumerator_complexSingletonParameters` and `normalizingDenominator_complexSingletonParameters`.
