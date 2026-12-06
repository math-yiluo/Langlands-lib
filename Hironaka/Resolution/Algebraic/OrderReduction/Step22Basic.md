# Step 2.2 of order reduction: its values and the order condition for the original boundary

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step22Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The Step 2.2 triple has the last ambient and weak transform of Step 2.1, with boundary given by the exceptional subfamily and the final strict transform of H appended last (`step22Triple_X`, `step22Triple_I`, `step22Triple_E`). At maximum order m, `step22_of_maxOrd_eq` applies boundary clearing at the tuned mark to this triple after tuning. Below m, `step22_of_maxOrd_lt` gives the empty sequence. The construction is of exact order m for this input and has no empty centers.

For the characteristic-zero maximal-contact data of Step 2.2, `isOrderSeq_step22_totalTransformSeq` also gives the exact order condition using the full transformed boundary from Step 2.1. Indeed, `notOriginal_of_mem_cosupp_step21` says no original boundary member's strict transform meets the cosupport after Step 2.1. At a point of that cosupport the full boundary thus subdivides the exceptional family with H appended by sending each member through the point to its own exceptional index. The order condition transports along this local subdivision.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step22Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
