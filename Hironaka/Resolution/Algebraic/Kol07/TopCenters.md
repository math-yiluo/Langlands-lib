# Blow-up sequences all of whose centers are empty

Module `Hironaka.Resolution.Algebraic.Kol07.TopCenters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Suppose every center ideal of a blow-up sequence S is the unit ideal, so every center is empty. `weakTransformSeq_last_eq_comap_composite_of_center_eq_top` identifies the final weak transform of an ideal I with its inverse image under the composite. `exists_isTopErasure_totalTransformSeq_of_center_eq_top` gives an order embedding of the inverse-image boundary indices into the final total transform, identifying the former members and leaving only unit ideals at the other indices. These follow by induction: an empty blow-up acts by inverse image on the old data and appends a unit exceptional ideal. `isIso_composite_of_center_eq_top` applies the corresponding result for stage maps at the last stage.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/TopCenters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
