# The going-up theorem for D-balanced ideals

Module `Hironaka.Resolution.Algebraic.Kol07.GoingUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of fixed dimension over a characteristic-zero field, I a D-balanced ideal of maximum order m, S a smooth hypersurface, and E a boundary such that E + S has simple normal crossings. In `IsDBalanced.isOrderSeq_pushforward`, a smooth sequence of order at least m on S for I restricted to S and the restricted boundary pushes forward along S ↪ X to an order-m sequence for (X, I, E).

The proof uses strong induction on the center index. For an already admissible prefix, `isSnc_totalTransformSeq_append_of_forall_lt` and `totalTransformSeq_comap_pullbackStageHom_of_forall_lt` give the normal crossings of the transformed boundary with the strict transform of S and identify its restriction there. These facts lift the next center’s normal crossings to X. The cosupport identity `cosupp_markedTransformSeq_pushforward_inter_eq_iInter` and D-balancedness transfer the order lower bound on the center; the preceding marked transforms keep maximum order at most m. This makes the pushed-forward sequence of order at least m, and since max-ord I = m (Remark 67) it is of order m. Here `cosupp_markedTransformSeq_pushforward_inter_eq_iInter` is Corollary 89 read on the push-forward, whose restriction to S is the original sequence on S with the stage inclusions as stage lifts.

`IsDBalanced.isOrderSeq_pushforward_of_not_subset_cosupp` specializes to the empty boundary, retaining the noncontainment of S in the cosupport in the formulation of Kollár’s Theorem 84. The boundary theorem itself does not require that extra hypothesis.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/GoingUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
