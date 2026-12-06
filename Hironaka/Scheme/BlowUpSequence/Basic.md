# Blow-up sequences: stages, composites, smoothness, and the deletion of empty blow-ups

Module `Hironaka.Scheme.BlowUpSequence.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

A `BlowUpSequence` is empty or a first blowup followed by a sequence on the blown-up scheme. `step` gives the individual projection and `stageMapBetween` composes projections from a later stage to an earlier one. `stageMapBetween_comp` gives composition across three indices, and `stageMapBetween_succ_castSucc` recovers one step. `exceptionalAt` extends the center ideal to the next stage; its support is exactly the inverse image of the center. `markedTransformSeq` iterates the controlled transform with its fixed mark.

`IsSmooth` asks for smooth centers over the field; `IsSmoothOfRelativeDimension` records a constant relative dimension for each center bounded by the original dimension. For a perfect field and an ambient scheme smooth of relative dimension `n`, the latter condition implies that each stage remains of dimension `n` over the field and its exceptional subscheme is smooth of dimension `n − 1` in the formal natural-number convention.

`IsTrivialAt` means the center ideal is invertible, hence the projection is an isomorphism. `IsEmptyAt` is the stronger condition that the center ideal is unit. `eraseEmpty` deletes only unit centers, transporting the tail through the inverse isomorphism. It produces `NoEmptyCenters`, is idempotent, and `length_eraseEmpty_add_card` counts precisely the steps deleted. The raw pullback operation preserves length, even if some centers become empty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
