# Admissible morphisms to `Spec R` and the local lifts to the affine blow-up

Module `Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`specIdealSheaf I` is the ideal sheaf of `I` on `Spec R`. For `f : Y → Spec R` and an open `V`, `sectionsHom` is the induced map `R → Γ(Y,V)`. For `V` affine, `ideal_comap_specIdealSheaf` identifies the sections over `V` of the inverse image ideal sheaf with the extension of `I` along this map, by the affine comap formula. If the image of `a ∈ I` generates this section ideal and is a nonzerodivisor, `liftOn` maps `V` into the `a`-chart by the affine blowup algebra lift. `liftOn_π` proves that its composite with the projection equals the restriction of `f` by compatibility of the algebra lift with the structure map.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/AffineBlowUp/Universal/Admissible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
