# Step 2.1 of order reduction: the rounds and the disjointness from the boundary

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step21Disjoint`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`step21Seq_zero`, `step21Seq_succ_of_lt` and `step21Seq_succ_of_not_lt` give the recursion for Step 2.1 on a characteristic-zero triple with the dimension and order bounds. Every prefix is an exact-order sequence without empty centers.

`disjoint_cosupp_step21` proves that after j rounds the order-≥m locus of the weak transform misses the strict transform of every initial boundary member at a position i < j. At the round treating i, the boundary-clearing property gives the disjointness, since the i-th member of the total transform is the strict transform of the original i-th member. Subsequent exact-order rounds preserve disjointness. `disjoint_cosupp_step21_final` takes j to be the original boundary size and covers every original member, not necessarily the accumulated exceptional members.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step21Disjoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
