# The data of marked order reduction: reading the fields

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Data`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For `B : BMOData n m` and a characteristic-zero marked triple T in `BMOClass n m`, `BMOData.ord_markedTransformSeq_lt` bounds the order of the final marked transform at each point by strictly less than m. It compares pointwise order to the maximum provided by B. `BMOData.markedCosupp_eq_empty` expresses the resulting emptiness of the final order-≥m locus, and `BMOData.maxOrd_endTriple_lt` states the maximum bound using the mark of T.

`BMOData.seq_append_top` says that appending a unit-ideal member at the end of the boundary does not change the sequence. The inclusion of the old indices into the left block is an order embedding, and the sole omitted member is the unit ideal, so the indifference property applies.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Data.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
