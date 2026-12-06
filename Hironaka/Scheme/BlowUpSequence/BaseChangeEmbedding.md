# The base change of a closed embedding

Module `Hironaka.Scheme.BlowUpSequence.BaseChangeEmbedding`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Given compatible maps `X → A` over a base `S` and Cartesian base changes of both schemes to `S′`, `baseChangeEmbedding` is the induced map `X′ → A′`. Its composites to `A` and `S′` are the evident ones by the pullback lift. `isPullback_baseChangeEmbedding` proves the square over `X → A` Cartesian by cancellation of pasted pullback squares. If the original map is a closed immersion, the new one is closed and `ker_baseChangeEmbedding` computes its kernel as the pullback of the original kernel to `A′`. With the chosen pullback objects, `baseChangeEmbedding_eq_pullback_map` identifies this construction with `pullback.map`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/BaseChangeEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
