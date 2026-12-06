# The loops of Steps 1 and 2 under an arbitrary smooth morphism

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.SmoothLoop`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For characteristic-zero marked triples in `BMOClass n m` related along a smooth morphism by `IsPullbackOfUpToUnits`, the source parameters for the first and second loops do not exceed the target parameters. `step1_eraseEmpty_pullback` and `step2_eraseEmpty_pullback` identify each source loop with the erased pullback of the corresponding target loop. They assume that all the input BO assignments are indifferent to unit boundary members.

When the active parameter agrees, `step1Round_eraseEmpty_pullback_of_eq` and `step2Round_eraseEmpty_pullback_of_eq` compare the rounds using smooth compatibility on the full pullback triple, then remove any omitted unit boundary members without changing the BO sequence. When the source parameter is strictly smaller, the round has only empty centers after pullback. For Step 2, `maxOrd_comap_sepIdeal_lt` proves the necessary bound: order at least ms of the pulled-back separating ideal would require both order at least m of the marked ideal and order at least s of the nonmonomial factor there, contradicting the smaller separation parameter. After matching or skipping a round, the induced triples preserve the pullback relation up to units. Induction on the decreasing target parameter and compatibility of erasure with concatenation give the loop identities.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/SmoothLoop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
