# Kollár's Lemma 61 in local form: the monomial computation

Module `Hironaka.Algebra.Local.ChartSubst`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a commutative coefficient ring, `IsLocalRing.chartSubst` substitutes YᵢYᵣ for Xᵢ with i < r and Yᵢ otherwise in a formal power series. All substituted series have zero constant term. The exponent map `IsLocalRing.chartExp` adds the sum of the exponents with index < r to the r-th exponent, changing no other coordinate. This map is injective; hence coefficients do not merge (`IsLocalRing.coeff_subst_chartSubst`), and monomials outside its image contribute zero.

If f has order exactly m and every supported monomial has degree at least m in the variables of index ≤ r, `IsLocalRing.exists_X_pow_mul_eq_subst_chartSubst` expresses the substituted series as Yᵣᵐg with ord g ≤ m. Define g by shifting the coefficient indices down in the r-th coordinate. A nonzero coefficient of total degree m in f survives under substitution, and its transformed total degree is at most 2m before division. The hypothesis on support is separate from the hypothesis on total order.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/ChartSubst.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
