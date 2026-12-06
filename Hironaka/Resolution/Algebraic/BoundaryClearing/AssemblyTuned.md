# Lemma 102 (1)–(2) for `m ≥ 1`, and the assembly over every field

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.AssemblyTuned`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.BD.bdData` assembles clauses (1)–(2) of [Kol07, Lemma 102] over characteristic-zero fields. For positive m its input is a family B of marked order-at-least assignments with domains containing the marked triples of dimension at most n − 1 at the tuning mark s(m). B must strictly lower the maximum order below the mark at the end and commute both with smooth morphisms and with field changes. `exists_bdData` identifies the resulting sequences with `totalFunctor`. The mark-zero branch uses `bdDataZero` and needs none of the inductive input.

For any order-sequence assignment F at order s(m) whose domain contains the tuned triples, `tunedFunctor_seq_of_maxOrd_eq` and `tunedFunctor_seq_of_maxOrd_lt` give the two values of `tunedFunctor` (F on the tuned triple at maximum order m, the empty sequence below), and `tunedFunctor_commutesWithSmooth` and `tunedFunctor_commutesWithBaseChange` pass the two commutation properties from F to it, by the class-generic `ofTunedClass_*` lemmas.

At positive mark, `dataFunctor_seq_of_maxOrd_eq` identifies the sequence with that for the tuned triple when the initial maximum order equals m; `dataFunctor_seq_of_maxOrd_lt` gives the empty sequence below m. `disjoint_cosupp_dataFunctor` transports disjointness of the final marked cosupport and the strict transform of Eʲ back from the tuned sequence via the stagewise equivalence of the order bounds. Below the mark the initial cosupport is already empty. `dataFunctor_commutesWithSmooth` and `dataFunctor_commutesWithBaseChange` apply the corresponding sequence comparisons through tuning. Clause (3) is not a field of the resulting data.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/AssemblyTuned.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
