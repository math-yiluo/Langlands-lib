# The final maximal order along a concatenation

Module `Hironaka.Scheme.BlowUpSequence.ConcatMaxOrd`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`maxOrd_comap_eqToHom` shows that transporting an ideal along a scheme equality preserves maximal order, by reducing to the identity map. `maxOrd_weakTransformSeq_concat_last` applies this to the terminal weak-transform formula for concatenation. Thus the maximum on the concatenation's last stage equals that obtained by starting the second sequence with the first one's terminal weak transform. This equality has no admissibility or smoothness hypothesis and is not an order bound.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/ConcatMaxOrd.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
