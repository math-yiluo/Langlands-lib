# Reading the coarse pair integral from the refined integral

`firstPastPairCoarseFlattenedSource` takes a coarse source section to the ordered pair realization and flattens it from there.

`firstPastPairCoarsePairTarget_read_of_flat` turns a flat-section formula for the refined exchange of the first factor with the inner pair into a formula for the literal pair integral. The two integrals use the same additive Haar measure. The inner parameters arise from real exponents and the inner induced representations are admissible.

The zero-outer-parameter comparison `exists_intertwiningIntegral_coarseStages_zero` transports the refined integral to the coarse stages. The source equivalence cancels with the inverse in `lastPairStagesFlatSource`. On the target, `firstPastPairCoarseTargetStages` transports the flattened section to the order consisting of the inner pair followed by the first factor. The section before flattening is determined by injectivity of `firstPairStagesFlatSource`. The integral commutes with the maps to the literal pair by `firstPastPairCoarsePairIntegral`, and `firstPastPairCoarsePairTarget_read` identifies the resulting target section.
