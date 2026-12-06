# Centres missing a subset of the base, and sequences with empty centres

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.CentersMiss`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`CentersMiss S U` asserts that no point of any center maps to U under its stage map. `CentersMissBefore` restricts this to indices below a bound. The condition passes to the indicated prefix in `centersMiss_take_of_centersMissBefore`, and `centersMiss_concat` uses the inverse image of U under the first composite for the second sequence. An order-at-least-m sequence with m ≥ 1 on a smooth fixed-dimensional ambient scheme in characteristic zero misses every set disjoint from the original ideal support.

For flat pullback, `center_pullback_eq_top_iff` says that a pulled-back center is empty exactly when the original center has no point over the range of the map. This compares the support pullback with the range of the lifted stage morphism. Hence if the centers of S miss the range of a flat h, every center of the pullback is empty (`forall_center_pullback_eq_top_of_centersMiss`), and conversely for the centers below an index (`centersMissBefore_of_forall_center_pullback_eq_top`). When all center ideals are unit ideals, `strictTransformSeq_eq_comap_of_forall_center_eq_top` and its marked counterpart identify the transforms with ordinary pullback; this follows by iteration of the one-step formula for the empty center. Along such a sequence the total transform of a family with only empty members has only empty members (`totalTransformSeq_component_eq_top_of_forall_center_eq_top`).

`centerContains_take_iff`: at indices below n, `CenterContains` on `S.take n` is `CenterContains` on S. `exists_mem_center_support_of_eraseEmpty_eq_cons`: a point of the first center of `S.eraseEmpty` is the image of a point of the first nonempty center of S, all earlier centers of S being empty. `isGenericPoint_of_mem_genericPoints_comap`: for an open immersion j and V(Z) irreducible (as when Z is integral, `isIrreducible_support_of_isIntegral`), the image of a generic point of j⁻¹V(Z) is the generic point of V(Z).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/CentersMiss.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
