# The functor `BMO_{n,m}` assembled

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Assembly`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Fix a characteristic-zero field and order-reduction data `BOData n d` for every d. For a marked triple T in `BMOClass n m`, `afterStep1` and `afterStep2` are the induced triples at the ends of the first two steps. They stay in the same class. The first has nonmonomial maximum order below m (`roundOrder_afterStep1_lt`); the second has separation order zero (`sepOrder_afterStep2_eq_zero`).

`bmoSeq` concatenates those two sequences with the monomial resolution `step3Seq` of the second induced triple. By `bmoSeq_isOrderGeSeq` it is a smooth blow-up sequence of order ≥ m for (X, I, m, E), since each step is one for the triple induced at the end of the previous step and the order condition concatenates. `bmoSeq_noEmptyCenters` follows by concatenating sequences with no empty centers, so `eraseEmpty_bmoSeq` leaves the result unchanged. `functor` packages this construction as an `OrderGeSeqAssignment`; no compatibility law is a field of this assignment.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Assembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
