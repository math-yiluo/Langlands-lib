# The total transform off the centre

Module `Hironaka.Scheme.Snc.TotalTransformOffCentre`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Outside the exceptional support, a point of the blow-up projects outside the center. The projection is an isomorphism there, so its stalk map is an isomorphism (`isIso_stalkMap_π_of_notMem_support`), giving `stalkMapπEquiv` between the stalks. The exceptional ideal is the unit ideal, so `stalkIdeal_strictTransformAlong_of_notMem_support` computes strict transform by inverse image. Thus x′ lies on the strict transform of D iff its image lies on D (`mem_support_strictTransformAlong_iff_of_notMem_support`).

For `totalTransformFamily`, consisting of strict transforms and the exceptional ideal, `exists_snc_data_totalTransform_of_notMem_support` transports the original parameter list and component assignment along the stalk equivalence. The exceptional index is not present among components through the point.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/TotalTransformOffCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
