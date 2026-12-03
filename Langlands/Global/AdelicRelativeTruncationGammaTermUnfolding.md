# Unfolding the Levi pairing of a term of Arthur's `Γ'` expansion

Module `Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding`.

For standard parabolic subgroups `R ⊆ Q` of the canonical standard parabolic family, the `Γ'`
expansion of a truncated Levi pairing gives integrals over `M_Q(F) \ M_Q(𝔸)¹` of sums over
`δ ∈ R(F) \ Q(F)`. This module adapts Arthur's rational-coset regrouping for trace kernels
(Arthur 1981, *The trace formula in invariant form*, §2, pp. 16–17) to this pairing. It unfolds
each integral to `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` and proves the measurability and invariance properties
of the factor `x ↦ Λ^{T,R} φ(x) Γ'^Q_R(H_0(x) − T, X)` used in the unfolding.

## Abstract unfolding

`EisensteinConstantTerm.unfold_discreteQuotientMeasure`. Let `Λ ≤ Γ` be discrete subgroups of a
second countable topological group `H` with a left invariant measure `μ`, and let `ρ_c ∈ Γ`
(`c` in a countable set) be such that every `γ ∈ Γ` lies in exactly one coset `Λ ρ_c`. Let `f` be
measurable and left `Λ`-invariant, and let `G₀ = ∑_c f(ρ_c ·)` be left `Γ`-invariant. If `f` is
integrable on `Λ \ H`, then `G₀` is integrable on `Γ \ H` and the two integrals agree; both
quotients carry the quotient measures of `μ` on fundamental domains (`discreteQuotientMeasure`).
The proof follows the Library proof of `properEisensteinTestVanishing`: the translates `ρ_c t` of
a strict fundamental domain `t` of `Γ` form a fundamental domain of `Λ`
(`isFundamentalDomain_iUnion_smul`), and the Library lemmas `lintegral_unfold` and
`integral_unfold` give the statement for that domain.

## Rational points

* `StandardParabolicFamily.exists_rationalRadical_mul_levi` (rational Levi decomposition): every
  rational point of `P_Q` is `n m` with `n ∈ U_Q(F)` and `m ∈ M_Q(F)`. The proof applies the Library
  decomposition `leviComponent_mul_radicalComponent` to the inverse.
* `map_levi_mem_rationalImage`, `rationalImage_radical_le_of_le`: `M_Q(F) ⊆ P_Q(F)` and
  `U_Q(F) ⊆ P_R(F)` for `R ≤ Q`.
* `range_intrinsicParabolic_eq_comap`: the parabolic `R ∩ M_Q` of the intrinsic standard family
  of `M_Q` is the inverse image of `P_R` in `M_Q` (from the Library
  `intrinsicStandardRootData`). Hence `map_intrinsicParabolic_mem_rationalImage`,
  `map_mem_rationalImage_of_mem_parabolicRationalNormOne` and
  `exists_rational_of_mem_parabolicRationalNormOne` give `(R ∩ M_Q)(F) ⊆ R(F) ∩ M_Q(F)`.
  Conversely, `rationalNormOne_mem_of_map_mem` shows that a rational point of `M_Q` whose image
  lies in `R(F)` lies in `(R ∩ M_Q)(F)`; it uses that rational points inject into adelic points
  (Library `rational_injective`).
* `ArthurTruncation.rationalImage_familyParabolic`: the rational points of the canonical
  family's parabolic `P_S` are those of `Standard.parabolicHom i ν S`.
* `ArthurTruncation.exists_leviCosetRepresentatives`: there are `ρ_c ∈ M_Q(F)`, one for each
  coset `c ∈ R(F) \ Q(F)`, with `δ_c ρ_c^{-1} ∈ R(F)` for the chosen representative `δ_c` of `c`,
  such that every `γ ∈ M_Q(F)` lies in exactly one coset `(R ∩ M_Q)(F) ρ_c`. Hence
  `R(F) \ Q(F) = (R ∩ M_Q)(F) \ M_Q(F)`.

## Measurability and invariance

* `continuous_linear_height`: `x ↦ ℓ(H_0(x))` is continuous for every real linear form `ℓ` on
  `𝔞_0`.
* `measurable_tauHat_relative`, `measurable_gammaPrime_height`: `x ↦ τ̂_{P_1}^{P_2}(H_0(x) − T)`
  and `x ↦ Γ'^P_R(H_0(x) − T, X)` are measurable. The second uses the product formula
  `ArthurRelative.gammaPrime_eq_prod`.
* `measurable_constantTerm_of_invariant`, `measurable_relativeTruncation`: constant terms and
  relative truncations of measurable functions with the relevant rational invariance are
  measurable. The proof follows the Library proof of `measurable_normOneTruncation_family`.
* `rationalParabolic_invariant_of_parabolicQuotient`: a function on `U_Q(𝔸) M_Q(F) \ G(𝔸)` is left
  invariant under `P_S(F)` and `U_S(F)` for every standard `P_S ⊆ Q`.
* `relativeTruncation_mul_gammaPrime_rationalParabolic_mul`: the integrand
  `Λ^{T,R} φ(x) Γ'^Q_R(H_0(x) − T, X)` is left invariant under `R(F)` (Library
  `relativeTruncation_rationalParabolic_mul` and `gammaPrime_rationalParabolic_mul`).

## The unfolding

`ArthurTruncation.integral_relativeCosets_unfold`. Let `μ_M` be a left invariant measure on
`M_Q(𝔸)¹`, `F'` a measurable function on `G(𝔸)` left invariant under `R(F)`, `ψ` a measurable
function left invariant under `Q(F)`, and `g ∈ G(𝔸)`. If `m ↦ F'(m g) conj(ψ(m g))` is integrable on
`(R ∩ M_Q)(F) \ M_Q(𝔸)¹`, then `m ↦ (∑_{δ ∈ R(F) \ Q(F)} F'(δ m g)) conj(ψ(m g))` is integrable on
`M_Q(F) \ M_Q(𝔸)¹` with the same integral. Here `F'(δ m g) = F'(ρ_c m g)` for the
representatives `ρ_c`. The sum is left `M_Q(F)`-invariant by the Library lemma
`tsum_nestedCosets_mul_right`, so the abstract unfolding applies with `Λ = (R ∩ M_Q)(F)` and
`Γ = M_Q(F)`.
