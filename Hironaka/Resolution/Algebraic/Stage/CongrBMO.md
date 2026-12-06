# Congruence of Theorem 107 in the dimension bound

Module `Hironaka.Resolution.Algebraic.Stage.CongrBMO`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over characteristic-zero fields, `Hironaka.BMO.data_congr` compares the marked order reduction at dimension bounds `n′ ≤ n`. It requires agreement of the ordinary assignments at every order on triples of both classes, together with the ordinary empty-boundary-member indifference used in the marked construction. The conclusion is equality of the assigned sequences on marked triples admitted at both bounds, not equality of data structures on different domains.

`step1_congr` compares removal of the nonmonomial part by induction on the round order; `step2_congr` compares separation by induction on separation order. Each single round uses the assumed ordinary agreement, at the round order or the mark times the separation order, respectively. `step3Seq_congr` uses independence of monomial realization under enlargement of the dimension bound. `bmoSeq_congr` transports the intermediate triples and concatenates the equal stage sequences.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/CongrBMO.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
