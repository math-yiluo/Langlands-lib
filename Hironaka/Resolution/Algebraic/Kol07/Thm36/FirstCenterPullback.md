# The first-centre index along a flat morphism meeting the generic point

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.FirstCenterPullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`firstCenterIndex_pullback_of_flat_of_le` compares an integral V(I) on a locally Noetherian scheme X with an integral V(I′) on a locally Noetherian scheme Y. For a flat h : Y → X assume h*I ⊆ I′ and that the generic point of V(I′) maps to that of V(I). The first containing index of the pulled-back sequence for I′ is the original index for I. Containment ascends using the ideal inequality; premature containment is ruled out by the unique point in the downstairs generic fiber before its stopping index.

`firstCenterIndex_pullback_of_flat_of_mem_range` treats the entire pulled-back ideal rather than an integral subscheme upstairs. It assumes V(I) integral and its generic point in the image of h, without integrality of the pullback. A center containing the upstairs strict transform before the downstairs stopping index would, by lifting the downstairs generic point at that stage, already contain the downstairs transform. Both results include the length default when no containing center exists.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/FirstCenterPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
