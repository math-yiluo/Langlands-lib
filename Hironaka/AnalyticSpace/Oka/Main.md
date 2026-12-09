# Oka's coherence theorem on affine analytic space

Module `Hironaka.AnalyticSpace.Oka.Main`.

`AnalyticSpace.isCoherent_sheafKn` gives local finite generation by section germs for the stalk kernels of matrices of analytic sections on `K^n`, for `K` real or complex. `AnalyticSpace.oka_coherent` states the result for the structure sheaf of the affine analytic space. The induction uses changes of coordinates and Weierstrass preparation to reduce a row to polynomial sections, then solves its bounded-degree relations using coherence in one fewer variable. The proof is organized along Freitag, chapter I, §10.3–10.4.

## Origin of the file

The module is a whole-file copy of `Hironaka/AnalyticSpace/Oka/Main.lean` from resolutionorg/hironaka at commit `044d89c9455859446fc5e986667319f910e15f4b` under the Apache License, Version 2.0. The copy adds a provenance notice and sets the upstream Lake options (`autoImplicit false` and `maxSynthPendingDepth 3`) after the imports. The licence text is in `licenses/Hironaka/LICENSE` and the file hashes are recorded in `licenses/Hironaka/MANIFEST.tsv.md`.
[Upstream Lean file](https://github.com/resolutionorg/hironaka/blob/044d89c9455859446fc5e986667319f910e15f4b/Hironaka/AnalyticSpace/Oka/Main.lean)
