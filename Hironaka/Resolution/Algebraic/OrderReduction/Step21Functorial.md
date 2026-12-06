# Step 2.3 of order reduction: functoriality of Step 2.1

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step21Functorial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`isPullbackOf_induced_last` and `isBaseChangeOf_induced_last` identify the triple at the end of a pulled-back exact-order sequence with the pullback of the original end triple along the last-stage map. These are the corresponding stagewise pullback results at the final index. The last-stage lift is smooth for a smooth map and surjective for a flat surjection.

Over characteristic-zero fields, `step21Seq_pullback_of_surjective` and `step21Seq_baseChange` compare each prefix of Step 2.1 along a smooth surjection and a field change, respectively. Both triples have the dimension and order bounds, and their original boundary positions correspond exactly. At each active position the induced triple satisfies the relevant pullback or field-change relation, so the input boundary-clearing data identify the next round. Compatibility of pullback with concatenation finishes induction. Both equalities are before erasure.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step21Functorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
