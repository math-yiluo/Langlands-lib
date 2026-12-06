# A lift lands in the chart of every stalk generator

Module `Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Kernel`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let `g` lift `f : Y → Spec R` to the affine blowup. `stalkIdeal_comap_of_comp_π` computes the pulled-back ideal at `y` as the extension of the exceptional stalk at `g(y)`; `stalkMap_comp_π_germ` gives the corresponding factorization for germs. If the pulled-back ideal is invertible and the image of `a ∈ I` generates its stalk at `y`, `affineBlowUp.mem_chart_of_generates` puts `g(y)` in the `a`-chart. Choose any chart of `b` through `g(y)`. The two generators differ by the image of the germ of `a/b`. The image of `b` also generates the stalk at `y`, so it is a nonzerodivisor because invertibility gives the stalk a nonzerodivisor generator; equality of principal ideals forces this ratio to map to a unit. A local stalk homomorphism reflects units, giving membership in the `a`-chart.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/AffineBlowUp/Universal/Kernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
