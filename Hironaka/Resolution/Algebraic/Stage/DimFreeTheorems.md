# Theorems 68 and 69 for the dimension-free functors over a base stage

Module `Hironaka.Resolution.Algebraic.Stage.DimFreeTheorems`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over characteristic-zero fields, `dimFreeBO_seq_eq_tower` and `dimFreeBMO_seq_eq_tower` identify a dimension-free value with any admissible stage value. Taking the maximum of the two dimension bounds allows tower coherence to compare both values there. The `dimFreeBO_maxOrd_lt` and `dimFreeBMO_maxOrd_lt` lemmas bound the order of the terminal weak and marked transforms strictly below `m`, respectively.

The `commutesWithSmooth` and `commutesWithBaseChange` lemmas use a common stage for the two triples. Smooth surjective pullback preserves the sequence without erasure; general smooth pullback erases empty centers. `dimFreeBO_indifferentToEmptyMembers` and `dimFreeBMO_indifferentToEmptyMembers` lift indifference to empty boundary members by the same comparison; for the marked functor it is a field of each stage, for the unmarked one it is `tower_bo_indifferentToEmptyMembers`, proved from `boOfBMO_indifferentToEmptyMembers` at stages `n + 1` and from both values being `nil` at stage `0`. Finally `dimFree_claim71_1` (Claim 71.1) identifies the ordinary and marked sequences when the boundary is empty and the original maximal order equals the positive mark, rather than merely being bounded by it. It is `tower_bmo_eq_bo_of_maxOrd` at stage `T.dim`, which applies `eq_BO_of_maxOrd` (clause (3) of Theorem 107) at stages `n + 1` and the dimension-`0` lemmas at stage `0`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/DimFreeTheorems.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
