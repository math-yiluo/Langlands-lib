# The graded Rees algebra: components and degree one

Module `Hironaka.Scheme.BlowUp.Rees.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`reesAlgebra.coe_component` writes the degree-`n` projection as the monomial with the `n`-th coefficient of the Rees polynomial. `reesAlgebra.degreeOne` is the `R`-linear map `a ↦ at` from `I` to its Rees algebra. `mem_grading_one_iff` follows from the homogeneous monomial normal form and identifies all degree-one elements as such images; `grading_one_eq_range` expresses it as equality of submodules.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Rees/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
