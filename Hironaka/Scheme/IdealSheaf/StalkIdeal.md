# The stalk of an ideal sheaf

Module `Hironaka.Scheme.IdealSheaf.StalkIdeal`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The identity `stalkIdeal_eq_map_germ` computes the stalk ideal using any affine neighborhood of the point. Two such neighborhoods admit a common affine refinement, and extension along a restriction followed by the germ gives the same ideal. Therefore all terms of the defining supremum agree.

For a morphism f : Y → X, `stalkIdeal_comap` computes the inverse image ideal at y by extension of the ideal at f(y) along the stalk map. This follows by taking compatible affine neighborhoods and using the compatibility of the section map with germs. A nonzerodivisor on an affine neighborhood remains a nonzerodivisor after passage to the stalk by localization. Hence invertibility of the ideal sheaf gives principal stalk ideals with nonzerodivisor generators. The lemma `stalkIdeal_vanishingIdeal_congr` identifies the stalks of two vanishing ideals when the closed subsets agree on an affine neighborhood.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/StalkIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.Hom.germ_appLE_apply` is `AlgebraicGeometry.Scheme.Hom.hironaka_germ_appLE_apply` here; `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.exists_mem_nonZeroDivisors_stalkIdeal_eq_span` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.exists_mem_nonZeroDivisors_stalkIdeal_eq_span` here.
- The header comment of the file says where it was copied from and what was changed.
