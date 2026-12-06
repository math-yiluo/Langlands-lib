# The projective bundle of a quasi-coherent sheaf, and projective morphisms

Module `Hironaka.Scheme.ProjectiveBundle.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a quasi-coherent module sheaf F on X, `projectiveBundleGluingData` consists of the affine projective bundles and their cartesian transition squares over the directed affine cover. The glued scheme is `Scheme.Modules.projectiveBundle` and its map to X is `Scheme.Modules.projectiveBundleπ`.

The predicate `HironakaIsProjective` for f : X → Y means that f factors through a closed immersion into the projective bundle of a quasi-coherent finite-type module sheaf on Y, followed by the bundle projection. The module in the witness need not be locally free.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ProjectiveBundle/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.IsProjective` is `AlgebraicGeometry.HironakaIsProjective` here; `AlgebraicGeometry.IsProjective.exists_isClosedImmersion` is `AlgebraicGeometry.HironakaIsProjective.exists_isClosedImmersion` here.
- The header comment of the file says where it was copied from and what was changed.
