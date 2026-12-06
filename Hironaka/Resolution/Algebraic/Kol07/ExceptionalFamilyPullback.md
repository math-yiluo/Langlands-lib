# The exceptional sub-family under pull-back

Module `Hironaka.Resolution.Algebraic.Kol07.ExceptionalFamilyPullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a flat morphism h : Y → X, `Hironaka.Sequence.subfamily_originalIdx_pullback` compares the subfamily at any stage obtained by excluding the transforms of selected original members. It agrees with the corresponding subfamily after pulling back the sequence and the starting family, via pullback along the stage morphism. The induction uses compatibility of the total transform with flat pullback and at each step carries the chosen original indices into the left summand of the enlarged index set.

`exceptionalFamily_pullback` takes all original indices as the excluded ones and specializes to the final stage. It gives equality of the exceptional subfamily of the pullback sequence with the pullback of the original exceptional subfamily along the final comparison map. No deletion of empty exceptional members is made.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/ExceptionalFamilyPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
