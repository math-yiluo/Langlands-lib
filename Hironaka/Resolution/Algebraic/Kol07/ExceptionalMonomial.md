# The pulled-back exceptional divisors form a simple normal crossing divisor

Module `Hironaka.Resolution.Algebraic.Kol07.ExceptionalMonomial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.isInvertible_exceptionalAt` gives invertibility of each step's exceptional ideal; `isInvertible_comap_stageMapBetween` preserves it when transporting to a later stage. The support of each exceptional member lies in the support of the total boundary at the stage where it is appended. The stage-map preimage lemmas propagate this support inclusion to later stages, using that an old divisor pulls back into the union of its strict transform and the new exceptional support.

For a characteristic-zero marked triple and a smooth blow-up sequence of order at least the mark, `isIdealOfSncDivisor_prod_comap_exceptionalAt` proves that the product of all exceptional ideals pulled up to the last stage defines an effective divisor supported on a simple-normal-crossings family. The product is invertible and supported on the final total boundary, which is SNC. It equals its monomial part, whose exponents are the orders at the generic points of the boundary support. The theorem concerns the pulled-back product, not a claim that the individual pulled-back divisors are disjoint. See [Kol07, 72] and [Kol07, Definition–Lemma 110].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/ExceptionalMonomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
