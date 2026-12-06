# The strict transforms along a sequence lie over each other

Module `Hironaka.Resolution.Algebraic.Kol07.StrictTransformSupport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a locally Noetherian scheme, `blowUpπ_mem_support_of_mem_support_strictTransform` sends a point of the strict transform of the subscheme defined by J to V(J). The strict-transform support is the closure of the inverse image of V(J) off the center, and the full inverse image of V(J) is closed.

Induction on the blow-up sequence gives `stageMap_mem_support_of_mem_support_strictTransformSeq` and `stageMapBetween_mem_support_strictTransformSeq`: the stage map to X sends the support of the strict transform at stage i into V(J), and the stage map from stage i to an earlier stage j sends it into the support of the strict transform at stage j. These are support inclusions, not equalities with the full inverse image.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/StrictTransformSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
