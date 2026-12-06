# Functoriality of the loops of Steps 1 and 2 under smooth surjections

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.LoopFunctorial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a smooth pullback of marked triples over a characteristic-zero field, `MarkedTriple.IsPullbackOf.induced_isPullbackOf` identifies the induced triple at each pulled-back stage with the smooth pullback of the corresponding induced triple, provided that the original and pulled-back sequences satisfy their order conditions. The structure maps commute, the marked ideal and ordered total boundary transform by inverse image, and the mark agrees. `MarkedTriple.isPullbackOf_induced_last` expresses this along the last-stage lift.

With `BOData n d` for all d, `step1_pullback_of_surjective` and `step2_pullback_of_surjective` prove that both loops commute with smooth surjective pullbacks within `BMOClass n m`. The nonmonomial and separating triples pull back and their parameters agree by surjectivity, so `step1Round_pullback` and `step2Round_pullback` apply the corresponding BO functor at the same index. After a round the last-stage lift is again smooth and surjective. Induction uses the strict decrease of the round parameter or separation order and joins the stages via pullback of concatenation. No steps are erased in these equalities.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/LoopFunctorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
