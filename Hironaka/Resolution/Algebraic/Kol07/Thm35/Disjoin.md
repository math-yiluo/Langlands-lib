# Making the components of a divisor disjoint: the definitions

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a finite indexed family G of ideal sheaves, `meetLocus G m` is the closed union of the intersections of the supports over all m-element subsets of indices. `disjoinCenter G m` equips it with the product of the ideals of these intersections, each intersection ideal being the sum of its members’ ideals. This definition does not reduce the ideal separately.

`disjoinSeqAux` blows up the center for m, then repeats at m − 1 on the strict transforms, terminating for m ≤ 1. `disjoinSeq` starts at the number of boundary members. `BlowUpSequence.originalIdx` tracks an original member inside the total transform through the successive left summand inclusions. `DivisorFamily.asSingle` replaces a family by the product ideal as one member; `DivisorFamily.collapse` does this for the selected members only, ordering the product before the others. `collapsedFamily` is the total transform at the final stage with the members indexed by `originalIdx`, the transforms of the original members, collapsed into one.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
