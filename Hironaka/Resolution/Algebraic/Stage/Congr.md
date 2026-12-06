# Congruence of Lemma 102 and Theorem 103 in the dimension bound

Module `Hironaka.Resolution.Algebraic.Stage.Congr`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.BD.bdData_congr` compares the boundary reduction assignments at bounds `n` and `n′` on a triple in both classes. The marked inputs must agree on common inputs of dimension at most `n′ − 1`. At mark `0` both are `zeroFunctor`, which uses no inductive input. At a positive mark with maximal order below the mark both values are empty; at maximal order equal to the mark the input is evaluated once, on the restricted tuned triple of dimension at most `n′ − 1`, and the equality survives the initial blow-up, the pushforward and the erasure of empty centers.

For `Hironaka.BO`, pointwise equality of the boundary assignments at common inputs yields equality in Step 2.1 by induction on the boundary index (`step21Seq_congr`). The branch in Step 2.2 at exact maximal order uses equality at the tuned order (`step22Functor_congr`). `step2Seq_congr` and `maxContactCase_congr` then compare the local constructions. If `n′ ≤ n`, `functor_congr` compares the global functors by uniqueness of globalization, using local agreement and commutation with the covering surjections, rather than equality of chosen covers. `data_congr` applies this to the marked inputs and their order-reduction and functoriality hypotheses at the two bounds.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/Congr.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
