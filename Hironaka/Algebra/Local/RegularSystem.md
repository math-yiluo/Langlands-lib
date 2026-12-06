# Regular systems of parameters: bases of `𝔪/𝔪²` and regular sequences

Module `Hironaka.Algebra.Local.RegularSystem`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a Noetherian local ring, a family in 𝔪 generates 𝔪 iff its classes span the cotangent space 𝔪/𝔪² over the residue field (`span_eq_maximalIdeal_iff_span_toCotangent_eq_top`). For a finite family of the minimal cardinality, generation is equivalent to those classes being a basis. In a regular local ring, `exists_regularSystem` supplies such a family of length dim R, and `exists_span_eq_maximalIdeal_of_notMem_sq` extends any y ∈ 𝔪 ∖ 𝔪² to one.

For a regular system of parameters x₀, …, xₙ₋₁ let Pᵢ = (x₀, …, xᵢ₋₁). For i ≤ n, `isRegularLocalRing_quotient_span_image_lt_and_ringKrullDim` gives regularity of R/Pᵢ and dim R/Pᵢ + i = dim R. The remaining classes generate its maximal ideal, with cardinality equal to the dimension, so the next class is outside its square. Apply the one-element regular quotient result and combine the two quotients. Each Pᵢ is prime, and for i < n the class of xᵢ is nonzero in the domain R/Pᵢ. This gives the list version `isRegular_of_span_eq_maximalIdeal`: any generating list of length dim R is a regular sequence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/RegularSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
