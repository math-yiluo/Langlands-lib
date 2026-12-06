# The data of Lemma 102 are nil at a unit member

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.NilAtUnit`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `Hironaka.BD.rawSeq_eraseEmpty_eq_nil_of_eq_top` gives the empty sequence if the selected boundary member is the unit ideal. The hypotheses are D-balancedness at the maximum order m, the ambient dimension bound n, and a lower-dimensional marked assignment defined at mark m. The restricted scheme is empty, so the assignment, which forbids empty centres, has no steps; the initial centre is also empty and disappears on deletion.

`bdData_nilAtUnitMember` gives the same property for the assembled boundary-clearing family at every mark under its inductive data. At mark zero the initial centre is empty; for a positive mark the sequence is empty below the mark and reduces to the raw-sequence result at the mark. This is a bookkeeping property of the construction, not a statement of the sources. See [Kol07, 32].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/NilAtUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
