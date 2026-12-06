# Before the first containing centre

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.FirstCenter`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`not_centerContains_of_lt_firstCenterIndex'` rules out containment before the first containing index even when no center contains the strict transform and the index defaults to the sequence length. On a locally Noetherian ambient scheme with integral V(I), `isIntegral_strictTransformSeq_of_le_firstCenterIndex` and `exists_isGenericPoint_strictTransformSeq_of_le_firstCenterIndex` apply up to and including the stage just before its blow-up. The strict transform stays integral, and its generic point is the unique point of that stage above the original generic point. `notMem_center_support_of_stageMap_eq_of_lt_firstCenterIndex` excludes the earlier centers from that fiber.

For a closed immersion with kernel TA.I into a characteristic-zero ambient triple, `ker_pullbackStageHom_last_BR_affine` identifies the kernel of the last-stage map for the restricted prefix with the ambient strict-transform ideal. It specializes the kernel formula for restriction of a blow-up sequence to a closed subscheme.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/FirstCenter.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
