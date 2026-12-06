# Smooth divisors are smooth of relative dimension `n − 1`

Module `Hironaka.Scheme.Snc.RelativeDimension`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a nontrivial standard smooth algebra S over a perfect field k and a prime 𝔮 of S with dim S_𝔮 + trdeg_k κ(𝔮) = m, `isStandardSmoothOfRelativeDimension_of_ringKrullDim_add_trdeg` shows that S is standard smooth of relative dimension m. By Mathlib's `IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth` it suffices that Ω[S⁄k] has rank m; it is free, so its rank is dim κ(𝔮) ⊗ Ω[S⁄k], which equals dim 𝔪/𝔪² + dim Ω[κ(𝔮)⁄k] = dim S_𝔮 + trdeg_k κ(𝔮) because S_𝔮 is regular and k is perfect. On schemes, `smoothOfRelativeDimension_of_forall_exists_affineOpen` shows that a morphism X → Spec k is smooth of relative dimension m when every point has an affine neighbourhood whose ring of sections is standard smooth of relative dimension m, and `exists_affineOpen_isStandardSmooth` gives such standard smooth affine neighbourhoods for a smooth morphism.

The main result, `smoothOfRelativeDimension_of_isSmoothDivisor`, is the converse of `isSmoothDivisor_of_smoothOfRelativeDimension`: if X is smooth of relative dimension n over a perfect field k and D is a smooth divisor (`IsSmoothDivisor`), then V(D) → Spec k is smooth of relative dimension n − 1, for every n, with n − 1 the truncated difference. V(D) is regular, hence smooth over k; on a standard smooth affine chart the dimension test above is applied at one point z. Its local ring is 𝒪_{X,x}/(a) with a ∈ 𝔪_x ∖ 𝔪_x², of dimension dim 𝒪_{X,x} − 1, with the same residue field, and dim 𝒪_{X,x} + trdeg_k κ(x) = n; the arithmetic is `natCast_add_eq_natCast_sub_one`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/RelativeDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
