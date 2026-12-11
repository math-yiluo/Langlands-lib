# The ordered target section of the coarse pair exchange

`firstPastPairOrderedCoarsePairTargetFactors` gives the block equivalences for the target of the coarse exchange in the order consisting of the inner pair followed by the first block. The domain uses the inner inductions with zero outer twists. The codomain uses the exchanged parameters of the literal pair consisting of the inner product and the first block.

`firstPastPairCoarsePairTarget_read` identifies the result of reading the literal permuted target with the ordered target section obtained by transporting the coarse stages. For the inner pair, `firstPairStagesFactors_pair_apply` and `lastPairStagesFactors_pair_apply` identify both block maps through the same twisted normalized product. For the singleton, both maps use evaluation at the identity after the one-block identifications. Equality of the underlying functions, including the zero-twist maps and the inverse literal-pair maps, gives heterogeneous equality of the block equivalences.

Functoriality of normalized induction then transports the section along the rank and block-shape identifications. The inverse block equivalences cancel those in `twistedPairSourceEquiv`, and the zero twist on the inner pair acts by the identity. The result uses heterogeneous equality to accommodate the permuted and ordered presentations.
