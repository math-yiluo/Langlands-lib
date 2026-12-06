# The order of a sum of powers

Module `Hironaka.Resolution.Algebraic.Order.SupPow`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`stalkIdeal_sup` says that the stalk of a sum of ideal sheaves is the sum of their stalk ideals. The germ map on an affine neighborhood preserves sums. Consequently `ord_sup_eq_min` expresses the order of the sum as the minimum of the two orders, without a smoothness hypothesis.

On a scheme smooth of fixed relative dimension over a characteristic-zero field, for positive m and s, `le_ord_pow_sup_pow_iff` shows that J₁^m + J₂^s has order at least ms precisely where J₁ has order at least s and J₂ has order at least m. The orders of the powers are the original orders multiplied by m and s; both multipliers can be canceled in the extended naturals. `setOf_le_ord_pow_sup_pow` states the resulting intersection of cosupports, and `leOrdAlong_pow_sup_pow_iff` applies the pointwise equivalence at the generic points of a closed set.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Order/SupPow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
