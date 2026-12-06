# The marked transform of a smaller ideal is contained in the birational transform

Module `Hironaka.Scheme.BlowUpSequence.MarkedLeWeak`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a smooth center at exact finite order `d` of `J`, with `I ⊆ J` and `m ≤ d`, `markedTransform_le_weakTransform_of_le` compares the controlled transform of `I` at mark `m` with the weak transform of `J`. The weak exponent is the exact center order, so monotonicity in the ideal and exponent gives the inclusion. Under the fixed smooth relative dimension and characteristic-zero hypotheses, `markedTransformSeq_le_weakTransformSeq_of_le` iterates the comparison along an ordinary sequence of order `d` for `J`. Hence `isOrderGeSeq_of_isOrderSeq_of_le` gives the same sequence of order at least `m` for `I`, since smaller ideals have at least the order of larger ones. The boundary and centers are unchanged.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/MarkedLeWeak.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
