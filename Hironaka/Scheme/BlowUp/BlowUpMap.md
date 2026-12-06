# The morphism of blow-ups induced by a morphism of the base

Module `Hironaka.Scheme.BlowUp.BlowUpMap`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a morphism `f : Y → X` pulling `I` back to an invertible ideal, `blowUp.lift_π` and `blowUp.eq_lift` express existence and uniqueness for the chosen map to the blowup. For any `h : Y → X`, `blowUpMap_π` makes the induced map on blowups commute with the projections and `eq_blowUpMap` characterizes it by that equation. Under flatness of `h`, `isPullback_blowUpMap` identifies the square as Cartesian: the flat base-change comparison gives a Cartesian map, and uniqueness identifies it with the chosen one. `eqToHom_comp_blowUpπ` and `exists_eqToHom_apply_eq` transport the projection and the points of a blow-up along an equality of centres `I = J`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/BlowUpMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
