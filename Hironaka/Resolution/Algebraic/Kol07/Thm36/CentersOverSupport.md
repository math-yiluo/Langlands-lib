# The centres of an order reduction lie over the cosupport

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.CentersOverSupport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`comap_stageMap_le_markedTransformSeq` shows that the total pullback of I is contained in the marked transform at each stage. The one-step marked transform is a colon by a power of the exceptional ideal, which contains the pulled-back ideal, and the inclusions iterate. For a scheme smooth of fixed dimension over a characteristic-zero field, `stageMap_mem_support_of_mem_center` uses order at least m ≥ 1 along the centers to put every center point in the support of the marked transform and hence over the original support of I. `stageMap_mem_support_of_mem_center_BP` applies this to the mark-one description of principalization for an empty-index boundary; it does not include disjoining centers from a nonempty boundary.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/CentersOverSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
