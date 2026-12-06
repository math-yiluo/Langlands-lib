# The invariant of the restriction argument

Module `Hironaka.Resolution.Algebraic.Monomial.Restrict.Invariant`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For `Sub L N`, `Sub.blowUp` preserves inclusion under the same list entry S: both transitions use the same index allocation and exponent update, and `blowUpNerve_mono` preserves the nerve inclusion. Thus `Sub.foldl` compares the two states after applying any common list of centers. In particular the Step 3 run of N applied to L ends in a substate of the final state of N (`sub_foldl_step3`).

`Sub.choice_eq_of_mem` identifies the choice on L with the choice on N filtered by the nerve of L, provided at least one chosen ambient face lies in that nerve. Such a face witnesses both the original maximal exponent sum and the lexicographically minimal label tuple among maximizers. Without such a witness the choices need not agree. `blowUp_nerve_of_forall_notMem` shows that when every face of S is nonempty and none lies in the nerve of L, the nerve of L is unchanged by blowing up S, although the transition still advances the counters.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Restrict/Invariant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
