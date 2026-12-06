# The pullback of a smooth blow-up sequence is smooth

Module `Hironaka.Scheme.BlowUpSequence.PullbackSmooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a smooth map g : Y → X and a center ideal Z on X, `smooth_subschemeι_comap_comp` preserves smoothness of the center over a base W when the original center V(Z) is smooth over W. The inverse-image subscheme square is cartesian, so its projection to V(Z) is smooth, and the result follows by composition. The fixed-relative-dimension version `smoothOfRelativeDimension_subschemeι_comap_comp` adds the relative dimensions of g and V(Z) → W.

The lemmas `IsSmooth.pullback` and `IsSmoothOfRelativeDimension.pullback` apply this to the centers of a sequence over a field. They use the corresponding stage maps, which are smooth by flat blow-up base change; in the second lemma a base change of dimension d adds d to the sequence's ambient relative dimension n.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/PullbackSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
