# The monomial split on a triple

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.SplitTriple`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a triple T, `isInvertible_monomialPart` and `monomialPart_mul_nonmonomialPart` give an invertible monomial part M(I) and the factorization M(I)·N(I) = I. `isNonzeroEverywhere_nonmonomialPart` retains the nonvanishing condition. If the boundary index is empty, `nonmonomialPart_of_isEmpty` gives N(I) = I.

In characteristic zero the order of M(I) equals that of I at each boundary generic point, while the order of N(I) there is zero. `monomial_eq_monomialPart_of_mul_eq` characterizes the factorization by the latter condition on the cofactor. Multiplying an everywhere nonzero ideal by a monomial leaves its nonmonomial part unchanged; an invertible ideal supported in the boundary equals its own monomial part.

`monomialPart_comap` and `monomialPart_baseChange` transport the monomial factor under smooth pullback of triples or field base change, respectively. `nonmonomialPart_comap` and `nonmonomialPart_baseChange` give the corresponding characteristic-zero identities. These follow from the flat pullback results because the relevant projection is flat and the pullback triple supplies a simple-normal-crossings boundary.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/SplitTriple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
