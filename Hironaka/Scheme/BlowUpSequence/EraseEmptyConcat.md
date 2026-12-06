# Deleting empty blow-ups through a concatenation

Module `Hironaka.Scheme.BlowUpSequence.EraseEmptyConcat`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`eraseEmptyLastHom S` maps the last stage after removing unit centers to the original last stage. Its recursion keeps the tail map on a nonunit first center; when the first center is unit, it incorporates transport of the tail through the inverse of the original first projection. `eraseEmpty_concat` identifies removal of empty centers in `S.concat T` with removal in `S`, followed by `T.eraseEmpty` pulled back along `S.eraseEmptyLastHom`. The proof recursively splits on the first ideal and uses pullback compatibility with concatenation. The transport is needed because `T` initially lives on the unmodified last stage. `eraseEmpty_eq_nil` covers all-unit sequences; `eraseEmpty_concat_eraseEmpty` says that erasing the second sequence in advance does not change the finally erased concatenation.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/EraseEmptyConcat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
