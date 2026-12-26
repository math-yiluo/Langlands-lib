# The split action on returning fibres

`padicSplitBlocks` proves `PadicSplitBlocksStatement` for the p-adic application of AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean case is separate.

Each returning weight is positive at the source. Apply `classicalCorootLabels` to write it as a difference of restricted standard weights with first coordinate of positive level. If the second weight is the negative of the first, `OppositeBlocks` supplies the contragredience required for the signed square. Thus `padicBlockDuality` identifies the opposite pair with the dual. The same labels and the given standard diagonals at the inverse lift let `padicBlockWeights` compute the weights of the actual Weil action at the chosen lift.

Use the vector space of each given pair also for the pinned representation, with trivial action. This is continuous. On a returning fibre, the triangular basis just obtained can be reindexed by the absolute coroots. The diagram is split, so the identity permutation and all coefficients equal to one give the required root basis. The Levi action is the actual Weil action because the pinned action is trivial, and the identity equivalence identifies the two underlying spaces. These data give the parameter with the original pair function and torus.
