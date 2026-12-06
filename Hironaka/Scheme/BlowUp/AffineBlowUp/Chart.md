# The charts of the affine blow-up

Module `Hironaka.Scheme.BlowUp.AffineBlowUp.Chart`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For each `a ∈ I`, `reesAlgebra.chartIso` identifies the degree-zero localization of the Rees algebra at `at` with `R[I/a]`. `affineBlowUp.chart` is the resulting open immersion `Spec R[I/a] → Bl_I(Spec R)`, with image the homogeneous basic open of `at`. `chart_π` computes its composite to `Spec R` by the algebra map from `R`.

`affineOpenCover` indexes the charts by all elements of the ideal; `affineOpenCoverOfSpan` reduces to any spanning set, because the degree-one generators span the irrelevant ideal in the needed sense. The empty spanning set for the zero ideal gives `affineBlowUp.isEmpty_bot`. For `a, b ∈ I`, `chart_preimage_chart` computes the inverse image of the `b`-chart inside the `a`-chart as the basic open of `ratio I a b = b/a`, using the formula for intersections in Proj and the chart ring equivalence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/AffineBlowUp/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
