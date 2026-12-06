# Open restriction of the affine blow-up is a pullback

Module `Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Restrict`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a ring map `φ : R → S` inducing an open immersion of spectra and `J = I S`, `affineBlowUp.isPullback_mapHom` states that the induced blowup morphism forms a pullback square with the two projections. `blowUpIsoPreimage` identifies the blowup on `Spec S` with the inverse image of the open image of `Spec S` in the blowup on `Spec R`.

The forward arrow factors the functorial blowup map through that inverse image by the projection formula. In the other direction the pullback of `J` is invertible there, since it is the restriction of the exceptional ideal. This gives `preimageToBlowUp` by the universal property. Uniqueness of lifts and the open immersion inclusions show that the two maps are inverse. The proof uses open restriction, not unrestricted nonflat base change.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/AffineBlowUp/Universal/Restrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
