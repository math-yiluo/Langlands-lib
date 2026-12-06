# The first-centre index across the deletion of empty blow-ups

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.FirstCenterEraseEmpty`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an ideal defining an integral closed subscheme in a locally Noetherian scheme, `strictTransformSeq_ne_top_of_le_firstCenterIndex` shows that its strict transform is nonempty up to the first containing stage, by persistence of the generic point. Thus `center_firstCenterIndex_ne_top` shows that an existing first containing center is not erased.

`firstCenterIndex_eraseEmpty` identifies the new stopping index with `eraseIdx` of the old one. In the absorbing case, the containing center is retained and a smaller containing index would lift to a smaller original one. In the nonabsorbing case both indices are the corresponding sequence lengths, and `eraseIdx_length` identifies these. `take_eraseEmpty_firstCenterIndex` then identifies the two operations of truncating before the absorbing step and deleting empty centers.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/FirstCenterEraseEmpty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
