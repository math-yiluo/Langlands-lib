# The inducing character on `GL_m(E)`

Let `E/F` be an extension of nonarchimedean local fields of degree `d > 0`
with an integral `F`-basis `b` of `E` (`IsIntegralBasis b`), let `ϖ` be a
uniformizer of `F` whose image `ϖ'` in `E` is a uniformizer of `E`, and let
`ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)`. This module
constructs the inducing character of the auxiliary test on `GL_m(E)` in
Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1 (printed
pp. 185–186). It is normalized so that the test on `GL_m(E)` built from it
matches the test on `GL_{md}(F)` built from the given data after the
transfer factor is taken into account; the factor `κ(c)^K` on the scalars
`c ∈ Fˣ` is the scaling of the transfer factor under `Fˣ`.

## Statement

`exists_extensionCharacter`: let `m > 0`, `ζ ∈ M_m(O_E)`, `a ≥ 1`, let `ψ`
be an additive character of `F` trivial on the maximal ideal, let `χ'`,
`λ`, `κ` be characters of `Fˣ` with values in the circle and `K ∈ ℕ`, and
assume

* `κ` is trivial on the units of `O_F` (the elements of valuation `1`);
* the kernel of `λ ∘ N_{E/F}` on `Eˣ` is open, where `N_{E/F}` is
  `LocalClassField.normUnits F E`;
* for every `c ∈ Fˣ` whose scalar matrix lies in `K_a(F) ⊂ GL_{md}(F)`,
  `χ'(c)⁻¹ = ψ_{β_G}(c) λ(c^{md})`, where `ψ_{β_G}` is the character of
  `K_a(F)` attached to `ψ` and `β_G = ϖ^{1-2a} ι(ζ)` (the compatibility of
  the inducing character on `GL_{md}(F)`).

Then there is a character `Λ_H` of the inducing group
`J_H = inducingGroup ζ ϖ' a` of `GL_m(E)` with open kernel such that

* `Λ_H(c) = χ'(c)⁻¹ κ(c)^K` for every `c ∈ Fˣ`, viewed as a scalar in `Eˣ`;
* `Λ_H(k) = ψ_{β_H}(k) λ(N_{E/F}(det k))` for every `k ∈ K_a(E)`, where
  `ψ_{β_H}` is the character of `K_a(E)` attached to `ψ ∘ Tr_{E/F}` and
  `β_H = ϖ'^{1-2a} ζ`.

## Proof

1. Let `B ≤ Eˣ` be the image of `Fˣ`, identified with `Fˣ` (the algebra
   map is injective), and let `N ≤ Eˣ` consist of the `z` whose scalar
   matrix lies in `K_a(E)`. Put `θ_B(c) = χ'(c) κ(c)^{-K}` on `B` and
   `χ_N(z) = (ψ_{β_H}(z) λ(N_{E/F}(z)^m))⁻¹` on `N`.
2. *Agreement on `B ∩ N`.* If `c ∈ Fˣ` lies in `N`, then
   `ι(c) = c` in `GL_{md}(F)` (`restrictionEmbedding_fieldScalar`) lies in
   `K_a(F)` (`restrictionEmbedding_mem_principalCongruence_iff`). The
   diagonal entries of this scalar and of its inverse are integral
   (`mem_range_integralMap_iff`), so `c` has valuation `1` and `κ(c) = 1`.
   By `betaChar_restriction`, `ψ_{β_H}(c) = ψ_{β_G}(c)`, and
   `N_{E/F}(c)^m = c^{dm}` because the finrank of `E` over `F` is `d`
   (`Algebra.norm_algebraMap`). The hypothesis on `χ'` then gives
   `θ_B(c) = χ'(c) = χ_N(c)`.
3. By `CharacterGluing.exists_extension_of_agree` there is a character
   `χ''` of `Eˣ` extending `θ_B` and `χ_N`.
4. `exists_inducingCharacter_of_twist`, applied over `E` with the additive
   character `ψ ∘ Tr_{E/F}`, the central character `χ''` and the twisting
   character `λ ∘ N_{E/F}`, gives `Λ_H` with open kernel,
   `Λ_H(z) = χ''(z)⁻¹` on scalars and `Λ_H(k) = ψ_{β_H}(k) λ(N_{E/F}(det k))`
   on `K_a(E)`. Its compatibility hypothesis is the formula for `χ''` on
   `N`. For `c ∈ Fˣ`, `Λ_H(c) = θ_B(c)⁻¹ = χ'(c)⁻¹ κ(c)^K`.
