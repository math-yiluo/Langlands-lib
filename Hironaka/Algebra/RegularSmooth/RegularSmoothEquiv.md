# Regular equals smooth over a perfect field

Module `Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a morphism f : X → Spec k locally of finite type over a perfect field k, `Scheme.mem_smoothLocus_iff_isRegularAt` characterizes smoothness at x by regularity of 𝒪_{X,x}. The regular-to-smooth direction chooses an affine neighborhood of x and applies the algebraic regular-local-ring criterion to its finite-type coordinate algebra at the corresponding prime. The other direction follows from regularity of smooth stalks. Since smoothness everywhere is equivalent to the smooth locus being all of X, `Scheme.smooth_iff_isRegular` identifies smoothness of f with `HironakaIsRegular X`. The perfectness assumption is used for the regular-to-smooth implication.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/RegularSmoothEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
