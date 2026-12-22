# Split classical parameters from the standard blocks

`PadicSplitBlocksStatement` concerns the p-adic application of AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean case is separate. The statement joins the matrix block description of the weight pairs to the split case of `PadicClassical.Parameter`.

Let $L$ be a standard Levi lattice of kind `odd`, `symplectic` or `even` with trivial diagram action. Take a weight path starting at its positive restricted coroots. Suppose the continuous Weil–Deligne pairs satisfy `BlockPairs` for a family $X$ of standard blocks over the base Weil group.

* `ArtinBlocks.OppositeBlocks` says that for each coordinate of positive level the block opposite its restriction has the contragredient class and the same dimension.
* `ArtinBlocks.StandardDiagonals` identifies the diagonal entries in triangular coordinates on each standard block with the values of one torus character on its absolute standard weights. The entries are indexed by a bijection, so multiplicities are retained.

For $w$ mapping to $-1$ by reciprocity, impose the diagonal condition at $w^{-1}$, accounting for the dual in `artinFactorPair`. Then a `PadicClassical.Parameter` exists at $w$ with split diagram, exactly the supplied family of pairs and the same torus. In particular the resulting parameter includes the duality and Levi action on the returning fibres. The hypotheses do not assert a central character comparison for an inducing representation.
