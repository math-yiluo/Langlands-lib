# Quotients by an arbitrary subset of a regular system of parameters

Module `Hironaka.Scheme.Snc.ParameterSubset`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a regular local ring and z₀, …, zₙ₋₁ a regular system of parameters (𝔪 = (z₀, …, zₙ₋₁), n = dim R), and let s ⊆ {0, …, n−1} be any finite set of indices [Kol07, Definition 24 (4)]. The equivalence `finsetEquiv` enumerates s first, in order, and then its complement. Reordering the parameters by it leaves their span equal to 𝔪 and turns (z_l : l ∈ s) into the ideal of an initial segment, so the quotient lemmas for initial segments of `Hironaka.Algebra.Local.RegularSystem` apply: R ⧸ (z_l : l ∈ s) is regular local (`isRegularLocalRing_quotient_span_image_finset`), of dimension n − |s| (`ringKrullDim_quotient_span_image_finset`, `natCast_sub_card_eq_ringKrullDim_quotient`).

For j ∉ s, z_j ∉ 𝔪² + (z_l : l ∈ s) (`notMem_sq_sup_span_image`): otherwise the class of z_j in 𝔪/𝔪² would be a combination of the classes of the z_l, l ∈ s, against the linear independence of a basis of the cotangent space. Hence z_j ∈ (z_l : l ∈ s) iff j ∈ s (`mem_span_image_iff`, `span_singleton_le_span_image_iff`).

The last section restates this for a surjective ring homomorphism φ : R → S with kernel (z_l : l ∈ s), through the isomorphism R ⧸ ker φ ≅ S: S is regular local (`isRegularLocalRing_of_ker_eq_span_image`) of dimension n − |s| (`natCast_sub_card_eq_ringKrullDim_of_ker`); the images of the z_l, l ∉ s, generate 𝔪_S (`span_range_comp_compl_eq_maximalIdeal`); for j ∉ s, φ(z_j) ∉ 𝔪_S² (`apply_notMem_maximalIdeal_sq`); and S ⧸ (φ z_j) is regular for every j (`isRegularLocalRing_quotient_span_singleton_apply`), since by `ker_mk_comp` the kernel of R → S ⧸ (φ z_j) is (z_l : l ∈ s ∪ {j}).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/ParameterSubset.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
