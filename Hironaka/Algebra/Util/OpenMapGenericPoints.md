# Generic points under open or surjective maps

Module `Hironaka.Algebra.Util.OpenMapGenericPoints`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let f : Y → X be continuous between T_0 quasi-sober spaces and Z ⊆ X closed. Here the generic points of a closed set are those of its irreducible components. If Y is Noetherian and f is open, `mem_genericPoints_of_mem_genericPoints_preimage` sends each generic point of f⁻¹(Z) to a generic point of Z, without requiring surjectivity. In the preimage of a component containing the image, remove the finitely many other components. The resulting open neighborhood maps to an open containing the target generic point; a lift in that neighborhood specializes from the given source generic point. The T_0 property then forces equality of the two images.

Conversely `exists_mem_genericPoints_preimage_of_mem_genericPoints` requires surjectivity, but neither openness nor Noetherianity. Lift a target generic point and generize inside the preimage; maximality of the target component forces the new point to have the same image.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Util/OpenMapGenericPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
