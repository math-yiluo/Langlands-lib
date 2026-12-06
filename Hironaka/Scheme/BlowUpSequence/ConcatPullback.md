# Pulling back a concatenation

Module `Hironaka.Scheme.BlowUpSequence.ConcatPullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`BlowUpSequence.pullbackLastHom S h` is the map from the last stage of the raw pullback to the original last stage, with the final index transported by the pullback length equality. For the empty sequence it is `h`; for a sequence starting with `D`, it is the corresponding last map for the tail along `blowUpMap h D`. `pullback_concat` uses these recursion formulas to identify raw pullback of a concatenation with the concatenation of the pulled-back first sequence and the second sequence pulled back by `pullbackLastHom`. Neither flatness nor erasure of empty centers is required for this equality of recursively constructed sequences.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/ConcatPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
