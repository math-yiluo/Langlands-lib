# The affine blow-up: separatedness and properness

Module `Hironaka.Scheme.BlowUp.AffineBlowUp.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a commutative ring `R` and ideal `I`, `affineBlowUp.isSeparated` and `affineBlowUp.isSeparated_π` give separatedness of the affine blow-up `Proj Rees(I)` and of its projection `affineBlowUp.π I` to `Spec R`, from the corresponding Proj instances. `affineBlowUp.isProper_π` assumes `I` finitely generated: its Rees algebra is then finite type over its degree-zero ring, so the Proj projection is proper, and the degree-zero identification with `R` is an isomorphism. For `R` Noetherian, the instance `affineBlowUp.isProper_π_of_isNoetherianRing` supplies the finite generation.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/AffineBlowUp/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
