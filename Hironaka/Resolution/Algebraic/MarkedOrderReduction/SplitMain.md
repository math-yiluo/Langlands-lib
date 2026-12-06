# The monomial split, III: the factorisation and its uniqueness

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.SplitMain`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a Noetherian space smooth over a field with a simple-normal-crossings boundary E, `Snc.le_monomialPart` proves I ⊆ M(I) for any ideal sheaf I. At a stalk the powers of the distinct prime regular parameters that divide each element of I also divide it jointly by their product. Invertibility gives divisibility by M(I), and `Snc.monomialPart_mul_nonmonomialPart` identifies the colon quotient N(I) by M(I)·N(I) = I.

In characteristic zero, `Snc.ord_monomial_mul_genericPoint` adds the monomial exponent to the order of the cofactor at the corresponding boundary generic point. If I is everywhere nonzero, `Snc.ord_monomialPart_of_mem_genericPoints` identifies the order of M(I) there with that of I, and `Snc.ord_nonmonomialPart_eq_zero` deduces order zero for N(I). `Snc.monomial_eq_monomialPart_of_mul_eq` proves uniqueness of the split when the cofactor has order zero there: the generic orders determine the monomial and cancellation of the invertible factor determines the cofactor. Multiplying an everywhere nonzero ideal by a boundary monomial only multiplies its monomial part, leaving its nonmonomial part unchanged (`Snc.monomialPart_monomial_mul`, `Snc.nonmonomialPart_monomial_mul`).

For any family, with no smoothness assumed, `nonmonomialPart_of_isEmpty_of` gives N(I) = I when E has no members, and `isNonzeroEverywhere_nonmonomialPart_of` shows that N(I) is nonzero everywhere when I is, since I ⊆ N(I).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/SplitMain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
