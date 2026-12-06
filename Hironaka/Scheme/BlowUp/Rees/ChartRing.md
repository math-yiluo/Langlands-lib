# The chart rings of the affine blow-up: `(R̃_{at})₀ ≅ R[I/a]`

Module `Hironaka.Scheme.BlowUp.Rees.ChartRing`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For `a ∈ I`, `reesAlgebra.evalInv` evaluates the Rees variable at `1/a`, taking `ct^n` to `c/a^n` and `at` to one. Thus it factors through localization at `at`. On the degree-zero localization `reesAlgebra.chartHom` sends `ct^n/(at)^n` to `c/a^n`. These fractions belong to `R[I/a]` since `c ∈ I^n`, and every element of that algebra has this form. If the fraction maps to zero, some power of `a` kills `c`, so the corresponding power of `at` kills the homogeneous numerator. This proves injectivity without requiring `a` to be a nonzerodivisor in `R`.

`reesAlgebra.chartRingEquiv` is the resulting ring isomorphism. `chartRingEquiv_fromZeroRingHom` checks compatibility with the base ring via the degree-zero constants of the Rees algebra.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Rees/ChartRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
