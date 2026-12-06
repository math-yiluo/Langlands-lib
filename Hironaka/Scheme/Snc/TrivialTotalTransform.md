# The total transform under a trivial blow-up

Module `Hironaka.Scheme.Snc.TrivialTotalTransform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In any commutative ring, (I : I) = (1) (`Ideal.colon_coe_self`), and a prime p is unchanged by the colon with a power of an ideal not contained in it (`Ideal.colon_pow_eq_self_of_isPrime`). In a regular local ring with a regular system of parameters z, each (z_c) is prime, since the quotient is regular local, hence a domain (`isPrime_span_singleton_of_parameters`), so (z_c) : (z_l : l ∈ s)^i = (z_c) for c ∉ s and s nonempty (`colon_pow_span_image_eq_of_notMem`). If (z_l : l ∈ s) = (g) with g a nonzerodivisor, then s is a single index (`exists_eq_singleton_of_span_image_eq_span_singleton`): s is not empty since g ≠ 0, and for j ≠ j′ in s, writing z_j = g b, a unit b puts z_{j′} in (z_j) and a non-unit b puts z_j in 𝔪².

On a scheme X, `saturate_eq_self_of_forall_stalk` shows that the saturation of D along an invertible Z (`HironakaIsInvertible`) is D when the colons of the stalks are contained in D_x at the points of D ∩ Z. `SncDataAt D Z x` records a regular system of parameters z at x with D_x = (z_c) and Z_x = (z_l : l ∈ s). Assume all local rings of X regular, Z invertible and `SncDataAt` at every point of D ∩ Z; then Z_x = (z_j). On the support of the saturation its stalks are those of D (`stalkIdeal_saturate_eq_of_mem_support`): for c ≠ j the colon computation gives (z_c), and for c = j the saturation has stalk (1). Hence the saturation has a regular subscheme when V(D) does (`isRegular_subscheme_saturate`), and if at every point of D ∩ Z the data can be chosen with c ∉ s, the saturation is D itself (`saturate_eq_self_of_snc_transversal`). For an isomorphism π, as for a trivial blow-up [Kol07, Definition 65], a D equal to its saturation has strict transform equal to its inverse image (`strictTransformAlong_eq_comap_of_saturate_eq`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/TrivialTotalTransform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
