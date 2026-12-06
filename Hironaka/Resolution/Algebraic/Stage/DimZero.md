# Dimension `0`: the base of the induction on the dimension

Module `Hironaka.Resolution.Algebraic.Stage.DimZero`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a triple over a field with dimension at most zero, `Triple.I_eq_top_of_hasDimLE_zero` proves the ideal is the unit ideal. A point in its support would have proper stalk ideal; the stalk is a field by smoothness of relative dimension zero, so that ideal would be zero, contrary to the triple hypothesis.

`OrderSeqAssignment.seq_eq_nil_of_hasDimLE_zero` and `OrderGeSeqAssignment.seq_eq_nil_of_hasDimLE_zero` force the ordinary and marked sequences to be empty when the order or mark is positive. The unit ideal has order zero and cannot admit a nonempty center satisfying the order constraint. No functoriality assumption is needed.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/DimZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
