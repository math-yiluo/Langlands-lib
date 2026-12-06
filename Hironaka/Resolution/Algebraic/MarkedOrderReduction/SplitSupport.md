# The monomial split, V: an invertible ideal sheaf supported on the family is a monomial

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.SplitSupport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a Noetherian space smooth over a characteristic-zero field with simple-normal-crossings family E, `Snc.eq_monomialPart_of_isInvertible_of_support_le` proves that an invertible ideal K with support contained in that of E equals its own monomial factor M(K).

Write K as M(K)·N(K). The cofactor N(K) is invertible and its support lies in that of K. At any generic point of the support of N(K), choose a boundary member through that point with regular parameter z. A local generator g of N(K) is not divisible by z: such divisibility would put the generic point of that boundary component in the cofactor's support, contradicting order zero there. But z is in the radical of (g) at the chosen generic point, so g divides a power of z. Since z is prime and does not divide g, g is a unit, contradicting the choice of point. Thus N(K) is the unit ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/SplitSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
