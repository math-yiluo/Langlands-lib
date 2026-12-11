# The ordered source section of the coarse pair exchange

`firstPastPairCoarseSourceSectionEquiv` removes the zero outer twists and uses `lastPairStagesFactors` to read the source as the normalized product of the twisted first factor with the inner normalized product.

`firstPastPairCoarsePairSource_read` compares this equivalence with first passing through `firstPastPairCoarsePairSource` and then applying `twistedPairSourceEquiv`. Functoriality of normalized induction cancels the inverse block equivalences. The zero twist on the inner pair acts by the identity. The comparison uses heterogeneous equality to accommodate the two presentations of the inner pair.
