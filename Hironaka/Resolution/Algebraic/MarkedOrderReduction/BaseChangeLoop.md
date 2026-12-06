# Clause (2) of marked order reduction: change of fields

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.BaseChangeLoop`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Given `BOData n d` for every d and a homomorphism σ between characteristic-zero fields, `Hironaka.BMO.commutesWithBaseChange` proves that the assembled marked order reduction of the base-changed triple is the pullback sequence, without deletion of any blow-ups. Both triples are in `BMOClass n m`, with their ideal, boundary and mark related by the specified field base change.

`step1_baseChange` and `step2_baseChange` follow by induction on bounds for the round and separation orders, respectively. Base change preserves these parameters and the nonmonomial and separating triples, so each active round uses the same BO index. The BO compatibility gives equality of that round's sequences. `MarkedTriple.isBaseChangeOf_induced_last` transfers the pullback square and marked data to the end of the round for the induction. For Step 3, `step3Seq_baseChange` uses the refining family obtained from the pulled-back boundary, allowing a component to split. The generic-point orders agree by base-change invariance, so the refined family is the new input to monomial realization. The tail lemmas assemble the three equalities using pullback of concatenation.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/BaseChangeLoop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
