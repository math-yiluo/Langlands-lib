# An ideal sheaf as a sheaf of modules

Module `Hironaka.Scheme.Modules.IdealSheaf`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an ideal sheaf I, `IsLocallyMem` on an open W requires a section of the structure sheaf to restrict into I on every affine open contained in W. These sections form the submodule presheaf `toSubmodule`. The lemma `mem_ideal_of_locally_mem` detects membership on an affine open from local membership near every point: refine by basic opens and use localization to check the ideal. It gives the sheaf condition (`isSheaf_toSubmodule`) by gluing in the structure sheaf and checking that the glued section still belongs to the subpresheaf.

The resulting module sheaf is `hironakaToModules`. On an affine open U, `isLocallyMem_iff` identifies its defining condition with membership in the original ideal I(U), using compatibility of the ideal data under affine restrictions. The linear equivalence `toModulesSectionsEquiv` identifies the two modules and `coe_toModulesSectionsEquiv_restrictionMap` identifies the restriction with the underlying ring restriction.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Modules/IdealSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.toModules` is `AlgebraicGeometry.Scheme.IdealSheafData.hironakaToModules` here.
- The header comment of the file says where it was copied from and what was changed.
