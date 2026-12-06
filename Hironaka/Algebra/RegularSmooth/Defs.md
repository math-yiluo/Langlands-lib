# Regular points of a scheme

Module `Hironaka.Algebra.RegularSmooth.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme X, `Scheme.IsRegularAt` means that the stalk 𝒪_{X,x} is a regular local ring. Such a point is a simple point in Hironaka's terminology. The set `Scheme.singularLocus` is the set of points where this fails, and `HironakaIsRegular` requires regularity at every point. The singular locus here is a set of points, not a closed subscheme or an assertion of closedness.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.IsRegular` is `AlgebraicGeometry.HironakaIsRegular` here; `AlgebraicGeometry.IsRegular.isRegularAt` is `AlgebraicGeometry.HironakaIsRegular.isRegularAt` here.
- The header comment of the file says where it was copied from and what was changed.
