# Deleting a member of an ordered divisor family: `E − E^j`

Module `Hironaka.Scheme.Snc.EraseFamily`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The operation `DivisorFamily.erase` drops component j by restricting the index set to the complement of j. Appending that same component back gives a family with indices equivalent to the original ones by `eraseAppendEquiv`; the equivalence preserves the component ideals, not necessarily their order. This suffices to transport SNC via `isSnc_erase_append`. Separately, `hasSncWith_component` says that a family with the SNC coordinates at every point has SNC with each of its own members.

The relation `IsEraseOf` describes any injection identifying one family with the components of another except j. It persists upon total transform, matching new exceptional components to each other and leaving the old omitted component omitted. If the original family is SNC on a scheme smooth over a field, a center contained in the omitted divisor and having SNC with the erased family also has SNC with the original family (`IsEraseOf.hasSncWith_of_le`). The proof reinserts that divisor by the local parameter replacement theorem and then reindexes; `hasSncWith_of_erase` is the case of `erase`. The containment is scheme-theoretic, with the divisor ideal contained in the center ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/EraseFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
