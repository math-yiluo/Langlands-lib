# Dehomogenization: the standard chart of `ℙ^{r-1}_R` is a polynomial ring

Module `Hironaka.Algebra.Proj.Dehomogenize`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a commutative ring and choose a variable Xⱼ of R[Xᵢ : i ∈ σ] with the usual grading. The isomorphism `dehom` identifies the polynomial algebra R[Yᵢ : i ≠ j] with the degree-zero localization (R[X]_{Xⱼ})₀ by Yᵢ ↦ Xᵢ/Xⱼ. The map `dehomogenize` sets Xⱼ = 1 and sends each other variable to Yᵢ. Since it inverts Xⱼ, it extends to the ordinary localization and provides a left inverse on the degree-zero chart. Surjectivity follows because every homogeneous fraction p/Xⱼᵈ, with p of degree d, is evaluation of p at the ratios: homogeneity extracts the right power of 1/Xⱼ (`aeval_mkX_of_mem`).

For an R-algebra S, `gradedMap` extends coefficients. Dehomogenizing on both sides and using polynomial base change yields `tensorEquiv`, the S-algebra isomorphism S ⊗_R (R[X]_{Xⱼ})₀ ≅ (S[X]_{Xⱼ})₀. The simple-tensor formula sends s ⊗ z to s times the extended-coefficient image of z, so this equivalence identifies the specified ring maps with a pushout (`isPushout_away`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Proj/Dehomogenize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
