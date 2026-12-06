# The blow-up commutes with restriction to opens

Module `Hironaka.Scheme.BlowUp.Glue.RestrictOpen`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an open `U ⊆ X`, `blowUp.restrictIso` identifies the blowup of `I` restricted to `U` with the open inverse image of `U` in `Bl_I X`. `restrictHomToPreimage` factors the induced blowup map through that open by its range, and `preimageToRestrict` uses the universal property, since the restricted exceptional ideal is invertible. Uniqueness of lifts and cancellation of open immersions show that the maps are inverse. `blowUp.isPullback_restrictHom` expresses the resulting Cartesian square for the chosen `blowUpMap` and does not require the open `U` to be affine.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Glue/RestrictOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
