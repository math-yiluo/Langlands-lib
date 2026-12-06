# Ideal sheaves are determined by their stalks: the stalk calculus

Module `Hironaka.Scheme.IdealSheaf.StalkLe`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Taking stalk ideals preserves zero, the unit ideal, products, powers and arbitrary suprema, by computing with one affine neighborhood and applying the ideal-extension formulas for its germ map. In particular `stalkIdeal_finset_prod` treats finite products. The stalk of `hironakaColon` is contained in the colon of the stalk ideals in general. For invertible K, `stalkIdeal_colon_of_isInvertible` gives equality: on an affine neighborhood the sections of the colon are the colon of the sections, and a colon by a finitely generated ideal commutes with localization. Taking the supremum over powers gives `stalkIdeal_saturate_of_isInvertible`.

The criterion `le_of_forall_stalkIdeal_le_of_isMaximal` checks inclusion of ideal sheaves by localizing the sections on each affine open at all maximal ideals. If X is Jacobson, these points of affine opens are closed in X, so `le_of_forall_stalkIdeal_le_of_isClosed` only requires the inclusion at the closed points of X.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/StalkLe.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
