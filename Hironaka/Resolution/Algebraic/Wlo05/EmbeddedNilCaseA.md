# The first centre of Step 2 when the hypersurface has an absorbed component

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedNilCaseA`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In the boundary reduction, `rawSeq_eraseEmpty_eq_cons_of_Zminus1_ne_top` identifies the first surviving center as `Zminus1` when this ideal is not the unit ideal, with derivative balance, exact maximal order, and the prescribed lower-dimensional input domain. The raw sequence already starts at that center, and erasure does not remove a nonempty center. `dataFunctor_seq_eq_cons_of_Zminus1_ne_top` specializes to mark one at a valid boundary index; the tuning at that mark leaves the original ideal unchanged.

For the empty-boundary maximal-contact branch at mark one, Step 2.1 is empty and the appended hypersurface is the only boundary used in Step 2.2. `step22_eq_cons_of_Zminus1_ne_top_aux` transports the first-center result to those data, and `maxContactCase_bdData_eq_cons_of_Zminus1_ne_top` identifies the first center of the assembled local sequence. These lemmas require order exactly one and a nonunit `Zminus1`; they do not cover the case where the initial center would be empty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedNilCaseA.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
