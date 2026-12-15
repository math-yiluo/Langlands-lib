# Mixed words for prescribed outside pairs

`KPTamePairExpansionStatement` concerns a twist-zero rank-two cover, a finite right-invariant quotient measure and an exceptional finite set whose complement consists of tame places. Fix the outside Haar measures. On every genuine discrete subspace with nonzero integral fixed vectors separately at every outside place one can choose pairs that come from principal embeddings and give the standard Hecke scalars (`RankTwoTameScalars`). Values on other subspaces are immaterial.

Every such choice works for every orthogonal decomposition into irreducibles spanning the discrete part. The support is the union of the supports of the discrete trace weights for trace-class operators with genuine discrete image fixed under every outside integral splitting. Its members belong to the decomposition and meet the hypotheses on subspaces above. On this support the chosen pairs give a `TameDiscreteExpansion`, including placewise bounded traces and unconditional sums for all mixed words with the residue factors removed by `tameScale`.

This internal strengthening of `KPTraceCoverData.exists_tameDiscreteExpansion` allows the same scalar data to be used for a reference subspace outside the decomposition. Its origin is the combination of `exists_tameOutside`, the rank-two power action, and `tameWordTrace`.
