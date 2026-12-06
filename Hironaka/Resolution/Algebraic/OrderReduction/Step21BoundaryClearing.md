# Step 2.1 of order reduction: the boundary-clearing sequence

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step21BoundaryClearing`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a characteristic-zero triple of dimension bounded by n and maximum ideal order at most m, `step21Seq` recursively applies the supplied `BDData n m j` at each original boundary position j in order. The sequence starts empty and stops adding rounds once j is outside the initial boundary range. At an active position it uses the triple induced at the end of the preceding rounds. `bdClass_induced_last` checks admissibility: the smooth dimension is unchanged, the weak transform keeps the maximum-order bound at the mark, and below the mark a sequence with no empty centers is empty. The total transform appends exceptional members, so each original position is still in range. Concatenation preserves the exact-order-m and no-empty-center conditions, which are included in the returned data.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step21BoundaryClearing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
