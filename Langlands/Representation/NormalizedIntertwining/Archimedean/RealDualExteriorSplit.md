# Splitting a dual exterior power over two blocks

A `TranslationSplit n a b` specifies two strictly increasing coordinate embeddings of sizes $a$ and $b$, with the first range entirely before the second. The linear map `dualInclusion p q` takes a tensor of dual basis vectors indexed by two subsets to the dual vector indexed by their ordered union. Its target has exterior degree $p+q$.

`TranslationSplit.realDualExteriorSplit` proves that each such map is injective and intertwines pullback by a matrix $X$ with pullback by its two diagonal submatrices whenever $X^{\mathsf T}$ preserves the two coordinate subspaces. If their ranges together cover the coordinates, then in each total degree $r$ the images for $p+q=r$ span the dual exterior power. The pullback is defined for arbitrary matrices, including singular ones.

## Derivation

The construction uses `TranslationSplit.join` and `extendBasis` from `RealTranslationBlockMinors` and `RealTranslationTensorInclusion`. Injectivity follows from recovery of each subset from the union. Pullback coefficients are minors with interchanged indices. On joined indices `minor_join` factors each minor, and the support lemma applied to the transpose excludes every other output index. The basis extension criterion gives the required intertwining identity.

For the spanning result take preimages of a given subset along the two embeddings. Coverage makes the joined subset equal to the original one. Equality of their cardinalities identifies the total degree, so the corresponding dual basis vector lies in one of the images. The result follows because these vectors span.
