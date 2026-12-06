# Morphisms into blow-ups

Module `Hironaka.Scheme.BlowUp.BlowUpMap.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Scheme.IdealSheafData.blowUp.lift` chooses the universal lift of a morphism whose pullback ideal is invertible. For any `h : Y → X`, `Scheme.Hom.blowUpMap` applies this to the projection from the blowup of `D.comap h` followed by `h`; the exceptional ideal on that blowup is invertible. No flatness is needed to define this morphism.

If `j : Y ↪ X` is closed and `Z` is an ideal on `Y`, `comap_map_of_isClosedImmersion` proves `(Z.map j).comap j = Z`, using the image isomorphism for the composite closed immersion. `Scheme.Hom.pushforwardBlowUp` uses this equality to identify the source with the blowup of the pulled-back center and then applies `blowUpMap`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/BlowUpMap/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
