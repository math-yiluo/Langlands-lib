# The irreducible components of a reduced Noetherian scheme

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a morphism from a reduced scheme, `radical_ker_eq_self` proves that its ideal sheaf kernel is radical, and `isReduced_image` gives a reduced scheme-theoretic image. On a reduced Noetherian scheme, the open neighborhood of an irreducible component obtained by removing the other components is integral, with closure the component. Over a perfect field and locally of finite type, `exists_isGenericPoint_mem_smoothLocus` puts the component generic point in the smooth locus by restricting to this open.

`isIntegral_irreducibleComponent_of_isReduced` gives integrality to the reduced closed component, and `isIntegral_subscheme_map_irreducibleComponentIdeal_of_isReduced` preserves it under a closed embedding. `map_genericPoint_eq_of_flat` identifies the image generic point when the image of a source component lies in a target component: a flat map lifts generalizations, and a component generic point has no proper generalization. `comap_irreducibleComponentIdeal_le` translates containment of component images into an ideal inclusion using radicality of the source component ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/ReducedComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
