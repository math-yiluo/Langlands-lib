# Constructibility and finiteness of the order function

Module `Hironaka.Scheme.IdealSheaf.Order.Constructible`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The quantity `maxOrd` is the supremum of the orders at all points; `topLocus` is the set of points with that value. Vanishing of a stalk ideal passes to a generalization by the stalk localization formula. In particular nonvanishing at the generic points of all irreducible components gives nonvanishing everywhere.

For a smooth scheme of fixed relative dimension over a characteristic-zero field, the finite exact-order loci are differences of consecutive closed order-at-least loci and hence locally closed. The maximum-order locus is closed by `isClosed_topLocus`, treating separately finite and infinite maximum. No topological Noetherianity is needed for that closedness.

In the same smooth setting, if the underlying space is also Noetherian, the descending chain of closed order-at-least loci stabilizes at the infinite-order locus (`exists_setOf_le_ord_eq_setOf_ord_eq_top`). On the set of nonzero stalk ideals this gives a uniform finite bound. Thus `finite_range_ord_and_isConstructible_preimage_ord` gives a finite-valued order stratification by constructible subsets, including the infinite-order stratum if present. On a set Z of points where the stalk ideal is nonzero the supremum of the orders is finite (`maxOrdAlong_ne_top`), and attained if Z is nonempty (`exists_ord_eq_maxOrdAlong`); for the whole scheme, `exists_ord_eq_maxOrd`, `maxOrd_ne_top` and `isGreatest_range_ord` need the stalk ideal nonzero at every point, and attainment needs X nonempty. A scheme quasi-compact and locally of finite type over a field is Noetherian (`Scheme.Hom.isNoetherian_of_field`), and the unit ideal sheaf has maximal order 0 (`maxOrd_top`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Constructible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
