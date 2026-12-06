# The empty boundary is a simple normal crossing divisor

Module `Hironaka.Scheme.Snc.EmptyFamily`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme smooth over a field, `isSnc_empty_of_smooth` shows that the empty divisor family is SNC. There are no component regularity conditions, and at every point regularity of the ambient stalk provides a parameter system, with the unique empty index assignment. The lemma `isSnc_of_isEmpty` gives the same for any divisor family with empty index type, again on a scheme smooth over a field.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/EmptyFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
