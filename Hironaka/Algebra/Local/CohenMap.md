# The map `Φ : K⟦X₁, …, X_d⟧ → R̂` of the Cohen structure theorem: construction

Module `Hironaka.Algebra.Local.CohenMap`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be Noetherian local, K its residue field, R̂ its completion, and x a finite tuple in the maximal ideal. Give R̂ a K-algebra structure. `IsLocalRing.levelEval` evaluates the total-degree truncation below n at the images of x in R̂/𝔪̂ⁿ. Terms of degree at least n vanish there, so the evaluation is multiplicative and is compatible under reduction to smaller n (`IsLocalRing.levelEval_compat`). Adic completeness glues the evaluations to the K-algebra map `IsLocalRing.cohenMap` : K⟦X₁, …, X_d⟧ → R̂, which reduces modulo 𝔪̂ⁿ to the level-n evaluation (`IsLocalRing.mk_cohenMap`), takes Xᵢ to the image of xᵢ (`IsLocalRing.cohenMap_X`) and C a to the image of a under the given algebra map (`IsLocalRing.cohenMap_C`). The construction itself does not require x to generate 𝔪 or the K-algebra structure to split the residue map. When R is a ℚ-algebra, the instance `IsLocalRing.coefficientAlgebra` makes R̂ a K-algebra through the chosen coefficient field, and `IsLocalRing.isCoefficientAlgebra_coefficientAlgebra` shows that it is a section of the residue map.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CohenMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
