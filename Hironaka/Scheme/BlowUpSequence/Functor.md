# Blow-up sequence functors on triples and marked triples

Module `Hironaka.Scheme.BlowUpSequence.Functor`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For `OrderSeqAssignment` and `OrderGeSeqAssignment`, `ext` reduces equality of assignments to equality of their sequences on all admitted triples, by proof irrelevance for the remaining fields. In characteristic zero, `induced` and `endTriple` record the stage and final triples, with the weak transform in the ordinary case, the marked transform `markedTransformSeq` and unchanged mark in the marked case, and the total divisor family in both. `endResult_fst` and `endResult_snd` identify the end result with the last stage and the composite; `isProper_endResult` applies properness of the composite on the locally Noetherian base.

`eraseEmpty_seq` and `center_ne_top` express that the assigned sequences already have no unit centers. `ofEraseEmpty` constructs an assignment from a family of proposed sequences by deleting their empty blow-ups, given a proof that each deleted sequence is of order `m` (in the marked case, of order `≥` the mark).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Functor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
