# Concatenation of blow-up sequences

Module `Hironaka.Scheme.BlowUpSequence.Concat`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`BlowUpSequence.concat S T` appends a sequence `T` on the last scheme of `S`. With an empty `S` it returns `T`; with a first center it keeps that center and recurses on the tail. The last scheme of the tail is definitionally the original last scheme, so the recursion needs no change of base for `T`. `length_concat` proves by induction that the lengths add.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Concat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
