# The vocabulary of blow-up sequence functors on triples

Module `Hironaka.Scheme.BlowUpSequence.FunctorVocabulary`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MarkedTriple` adds a natural-number mark to a triple. `Triple.IsOrderBlowUp` and `MarkedTriple.IsOrderGeBlowUp` are the single smooth blow-ups of order `m`, respectively `≥ m` (smooth center, snc with `E`, order of `I` along the center `= m`, respectively `≥` the mark). `IsOrderSeq` requires smooth centers, compatibility with the current simple normal crossings boundary, and exact order at the center generic points of the weak transforms. `IsOrderGeSeq` instead requires a lower bound by the fixed mark for the marked transforms. The hypothesis `max-ord I = m` of Kollár's definition is not part of `IsOrderSeq`. `OrderSeqAssignment` and `OrderGeSeqAssignment` give sequences on a chosen class with these properties and no empty centers; the assignment structures alone do not imply functoriality.

`IsPullbackOf` matches the structure maps, inverse-image ideals and pulled-back boundary families; the marked form also matches the marks. `CommutesWithSmooth` compares raw pullback for smooth surjections and pullback followed by erasure for general smooth maps. `CommutesWithBaseChange` uses the Cartesian field-extension data and raw pullback. In `ClosedEmbedding` the ideal on the ambient triple is the push-forward `TY.I.map j` and the boundary of the subscheme is the restriction `TX.E.comap j`; `CommutesWithClosedEmbeddings` asks that the value on the ambient triple be the push-forward of the value on the subscheme, and `WeaklyCommutesWithClosedEmbeddings` that the pullback along `j` of the value on the ambient triple be the value on the subscheme. Both have versions restricted to empty boundary (`…OfEmptyDivisor`).

`IsSigmaOf` records coproducts with their restricted triple data; `ClosedUnderSigma` requires closure for finite nonempty families. `IsAffineScheme`, `affineCover`, `coverScheme`, `coverDesc`, `coverPair`, `coverFst` and `coverSnd` set up the finite affine cover `X' = ∐ Uᵢ → X` and `X' ×_X X'`. `IsGlobalizationClass M` asks that the members of `M` be smooth, that `M` be stable under base change and closed under coproducts; `openImmersionCoprods` is the class of coproducts of open immersions. `GlobalizationData` asks that each point of a global triple be in the image of an `M`-morphism from a local triple with pullback data, and that the local class be closed under finite nonempty disjoint unions; `CommutesWithSurjectionsIn` is commutation with the surjections in `M`. `IsLocalCover` records a surjection in the chosen class with compatible pullback data, and `LocalCoversFibreClosed` requires the fiber product of two such local covers of a common global triple to be in the local class when equipped with the pullback data. `AgreeOnOverlaps` compares whole raw sequences on pairwise overlaps.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/FunctorVocabulary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
