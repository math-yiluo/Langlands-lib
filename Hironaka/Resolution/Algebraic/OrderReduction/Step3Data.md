# Order reduction as data: `BO.dataOfBD` and `BO.data`

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step3Data`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.BO.dataOfBD` constructs `BOData n m` from boundary-clearing data at every mark and position, assuming their indifference to removal of empty boundary members. It packages the global exact-order sequence assignment over each characteristic-zero field, its final weak-transform order drop and its compatibility with smooth maps and field changes.

`Hironaka.BO.data` obtains the boundary-clearing input from a marked sequence assignment whose domain contains dimension-≤(n − 1) triples at the tuned marks. It requires a terminal order drop for that assignment, compatibility with smooth pullback and field changes, and indifference to deleting empty (unit-ideal) boundary members. The induced boundary-clearing data supply the hypothesis of `dataOfBD`. `exists_dataOfBD` and `exists_data` express existence with the assignments identified; the closed-embedding clause is not a field of this package.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step3Data.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
