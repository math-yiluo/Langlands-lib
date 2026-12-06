# Positions of the original members in the total transform

Module `Hironaka.Resolution.Algebraic.Kol07.TotalTransformPositions`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`monoEquivOfFin_lex_inl` says that the first |α| positions in the increasing enumeration of the lexicographic sum of two finite linear orders α and β are the corresponding positions of α in the left summand. The proof counts the left block and compares the induced increasing enumeration with that of α.

An ordered total transform adds one exceptional member after all strictly transformed old members. Accordingly, `nth_totalTransform_inl` identifies the member of the new family at an old position with the strict transform of the old member at that position. `nth_totalTransformSeq_of_lt` iterates this identity: at any stage, each position from the initial family contains the sequence strict transform of the original member.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/TotalTransformPositions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
