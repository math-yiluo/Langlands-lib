# Invariance of the order under open immersions, isomorphisms and completion

Module `Hironaka.Scheme.IdealSheaf.Order.Invariance`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an open immersion f : Y → X, `ord_comap_of_isOpenImmersion` says that the order of an inverse image ideal at y equals the order at f(y), since the map of local rings is an isomorphism. The same holds for isomorphisms and for inclusion of an open subscheme. Along an isomorphism, surjectivity on points also preserves the supremum of orders (`maxOrd_comap_of_isIso`).

For a locally Noetherian scheme, `ord_eq_ord_map_adicCompletion` computes the order of a stalk ideal after extension to the maximal-ideal-adic completion. The local completion theorem preserves the containment tests by powers of the maximal ideal, so this is an equality of extended-natural orders.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Invariance.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
