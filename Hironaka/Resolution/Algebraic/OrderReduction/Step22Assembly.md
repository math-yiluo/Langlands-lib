# Step 2 of order reduction: the assembled sequence and the maximal-contact case

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step22Assembly`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`step2Seq_eq` expresses Step 2 as full clearing of the original boundary followed by Step 2.2. On a characteristic-zero triple with the dimension and order bounds, a positive mark and a smooth maximal-contact divisor H, `isOrderSeq_step2Seq` and `noEmptyCenters_step2Seq` give an exact-order sequence without empty centers. The final weak transform has maximum order below m (`maxOrd_step2Seq_lt`), by the order drop of Step 2.2 and the final-stage identity for concatenation. Both sequences equal their versions with empty blow-ups deleted (`eraseEmpty_step2Seq`, `eraseEmpty_maxContactCase`).

For a triple of `BOClass n m`, `maxContactCase_of_maxOrd_eq` identifies the construction using H with Step 2 on the tuned triple at the tuned mark when the maximum order equals m. Retuning keeps H of maximal contact. Below m, `maxContactCase_of_maxOrd_lt` gives the empty sequence. The comparison of exact-order sequences and final weak-transform bounds under tuning proves `isOrderSeq_maxContactCase` and `maxOrd_maxContactCase_lt` for the original ideal and mark. Neither branch introduces an empty blow-up.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step22Assembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
