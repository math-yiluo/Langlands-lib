# The monomial and nonmonomial parts of an ideal sheaf

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.MonomialPart`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`DivisorFamily.monomial E a` takes the product, over the members of E and the generic points η of each member's support, of the reduced ideal of the closure of η raised to `a η`. The exponent is attached to an irreducible component, not to its entire family member.

`monomialPart I E` uses the exponent `(I.ord η).toNat`; the definition takes a natural-number conversion of extended order. `nonmonomialPart I E` is the ideal-sheaf colon `(I : M(I))`. The displayed identities `monomialPart_eq_monomial` and `nonmonomialPart_eq_colon` are definitional. Invertibility and the product factorization are not asserted here.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/MonomialPart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
