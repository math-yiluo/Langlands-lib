# D-balanced ideal sheaves: order `m` or `0`, cosupport, restriction, going up

Module `Hironaka.Resolution.Algebraic.Balanced.Order`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Scheme.IdealSheafData.ord_le_ord_comap` compares order with pullback along any scheme morphism: order at the image is at most order at the source point, by the local stalk map. On a scheme smooth of fixed relative dimension over a characteristic-zero field, `IsDBalanced.ord_eq_zero_or_le` proves order zero or at least m for a D-balanced ideal sheaf. For m > 0, order less than m forces Dᵐ⁻¹I to have unit stalk. Balancedness puts its mth power inside I at that stalk. With maximum order m the only values are zero and m; with positive mark, `IsDBalanced.cosupp_eq_support` identifies cosupport with the support of the closed subscheme.

`IsDBalanced.cosupp_restrict` gives equality between the marked cosupport on a closed subscheme and the inverse image of the ambient cosupport; a unit stalk remains a unit on restriction. `IsDBalanced.isOrderBlowUp_of_restrict` then yields exact ambient order m along a centre contained in a closed subscheme smooth of relative dimension n − 1, given maximum order m and restricted order at least m along the restricted centre. The proof extends the latter inequality from generic points to all points of its support before using restriction. The conclusion is the order equality, not all the blow-up admissibility conditions. See [Kol07, Definition 83].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Balanced/Order.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
