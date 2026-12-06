# An ideal sheaf on a locally Noetherian scheme is of finite presentation

Module `Hironaka.Scheme.Modules.IdealSheafFinite`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an affine open U and r in Γ(X,U), `isLocalizedModule_toModules_resₗ` identifies restriction of the module sheaf associated to I to D(r) with localization at the powers of r. Under the affine equivalences of sections with ideals, restriction is extension of the ideal along the ring localization. The proof checks invertibility of the denominators, representation by fractions and equality after clearing a denominator. This proves `isIso_fromTildeΓ_toModules` for the restriction to an affine spectrum by the basic-open criterion.

If X is locally Noetherian, each affine ideal is a finitely presented module over its Noetherian coordinate ring. Combining the affine counit isomorphism with those finite module presentations gives `isFinitePresentation_toModules` for the associated sheaf of modules. The localization and affine counit results do not require local Noetherianity.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Modules/IdealSheafFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
