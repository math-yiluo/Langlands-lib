# Coordinate systems as étale maps to affine space: the definitions

Module `Hironaka.Scheme.Smooth.CoordinateSystem`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

An `EtaleCoordinates` datum consists of n sections on an affine open U whose joint morphism `EtaleCoordinates.hom` from U to affine n-space is étale. This is a condition on the morphism, not on whether the sections vanish at a point.

For a tuple a in kⁿ, `ratPoint` is the prime kernel of evaluation at a. It is maximal since evaluation is surjective by the constants; `mem_ratPoint_asIdeal_iff` gives membership exactly by vanishing at a. The abbreviation `origin` takes all coordinates equal to zero.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/CoordinateSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
