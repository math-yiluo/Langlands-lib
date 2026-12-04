# Restriction of scalars and congruence subgroups

Let `E/F` be an extension of nonarchimedean local fields with an integral
basis `b` (`IsIntegralBasis b`), and `ϖ` a uniformizer of `F` whose image
`ϖ'` in `E` is a uniformizer of `E`. Write `ι = restrictionEmbedding b m` and
`K_a(E)`, `K_a(F)` for the principal congruence subgroups of level `a` of
`GL_m(O_E)` and `GL_{md}(O_F)` (`principalCongruence`). This module
computes the preimage under `ι` of the support `ζ_G Fˣ K_a(F)` on
`GL_{md}(F)`: it is `ζ_H Fˣ K_a(E)`. The construction used here follows
Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1–A.2 (printed
pp. 185–186), with the scalar support window of
`Langlands.BaseChange.AuxiliaryGroupTest`. In it, this preimage is the
window of the single summand `f₁ = A · Δ · (φ ∘ ι)` of the test on `GL_m(E)`.
The assembled test `∑_τ μ_H(K_τ)⁻¹ · f₁ ∘ τ` (`galoisSum` of
`Langlands.BaseChange.AuxiliaryMatchingAssembly`) has support contained in
the union of the Galois translates `τ⁻¹(ζ_H Fˣ K_a(E))`. It is not supported
in `ζ_H Fˣ K_a(E)` in general. For instance, take `F = ℚ₂`, `E` the
unramified quadratic extension, `m = 1`, and `ζ_H` a unit of `E` with
residue outside `𝔽₂`; the construction gives `f₁(ζ_H) ≠ 0`. Write `σ` for the nontrivial
automorphism. The residues of `ζ_H` and `σ(ζ_H)` are not proportional over
`𝔽₂`, so `σ(ζ_H)` lies outside the window. At `σ(ζ_H)` the summand for
`τ = 1` vanishes, while the summand for `σ` equals
`μ_H(K_σ)⁻¹ f₁(ζ_H) ≠ 0`.

## Statements

* `IsIntegralBasis.restrictionIntegral_eq_smul_iff`: an integral matrix `Z`
  is `ϖ'^a` times an integral matrix exactly when its restriction is `ϖ^a`
  times an integral matrix.
* `mem_ker_of_sub_one_eq_smul`: a matrix `1 + π^a B` lies in the kernel of
  reduction modulo `π^a`.
* `IsIntegralBasis.restrictionUnits`: restriction on `GL_m(O_E)`.
* `restrictionEmbedding_mem_principalCongruence_iff`:
  `ι(h) ∈ K_a(F) ↔ h ∈ K_a(E)`.
* `restrictionEmbedding_zetaGL`: the restriction of `ζ_H` (as an element of
  `GL_m(E)`) is `ζ_G`, the element of `GL_{md}(F)` given by the integral
  restriction of `ζ_H`.
* `restrictionEmbedding_mem_testSet_iff`: `ι(h)` lies in the support
  `ζ_G Fˣ K_a(F)` (`testSet`) exactly when `h = ζ_H · c · k` with a scalar
  `c ∈ Fˣ` (`fieldScalar`) and `k ∈ K_a(E)`.

## Proof

* If the restriction of `Z` is `ϖ^a W`, the restriction of `ϖ^{-a} Z` is the
  integral matrix `W`, so `ϖ^{-a} Z` is integral
  (`IsIntegralBasis.restriction_mem_iff`) and `Z = ϖ'^a (ϖ^{-a} Z)`. The
  converse is the `O_F`-linearity of restriction.
* If `ι(h) ∈ K_a(F)`, then `ι(h)` and `ι(h⁻¹)` are integral, so `h ∈ GL_m(O_E)`;
  `ι(h) - 1 = ι(h - 1)` is `ϖ^a` times an integral matrix, so `h - 1` is `ϖ'^a`
  times an integral matrix. The converse is the same computation.
* For the support: if `ι(h) = ζ_G c k_G` with `k_G ∈ K_a(F)`, then
  `k = c⁻¹ ζ_H⁻¹ h` satisfies `ι(k) = k_G`, hence `k ∈ K_a(E)`; restriction maps
  the scalar `c` of `GL_m(E)` to the scalar `c` of `GL_{md}(F)`
  (`restrictionEmbedding_fieldScalar`).
