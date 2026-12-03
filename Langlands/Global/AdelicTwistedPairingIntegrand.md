# The integrand of the twisted integrals of truncated forms

Module `Langlands.Global.AdelicTwistedPairingIntegrand`.

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §5.2,
p.320) defines the `ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)` as the sum over the standard
parabolic subgroups `Q ⊆ P` of the integrals over `Q(F) \ G(𝔸)¹` of

`Λ^{T,Q}φ(x) · conj(Λ^{T,Q}ψ(x)) · e^{⟨ω, H_Q(x)⟩} · τ_Q^P(H_0(x) − T) · τ̂_P(H_0(x) − T)`,

the function `ArthurTruncation.twistedPairingIntegrand` of the module
`Langlands.Global.AdelicRegularizedTruncatedInnerProduct`. Before the integrals can be estimated,
the integrand has to be a well-defined, measurable function on the quotient `Q(F) \ G(𝔸)¹`. This
module proves these measure-theoretic facts; it contains no estimate.

## Invariance under `Q(F)`

* `ArthurTruncation.levelProjection_height_rationalParabolic_mul`: for `Δ_0^Q = J ⊆ Δ_0`,
  `γ ∈ Q(F)` and `x ∈ G(𝔸)`, `H_Q(γx) = H_Q(x)`. The Library theorem
  `height_sub_mem_parabolicCorootSpan` puts `H_0(γx) − H_0(x)` in the span of the coroots of `J`,
  which is the kernel of the projection `levelProjection … J` onto `𝔞_Q`.
* `ArthurTruncation.twistedPairingIntegrand_rationalParabolic_mul`: for `SQ ⊆ SP ⊆ Δ_0` and `φ`,
  `ψ` left invariant under `Q(F)`, the integrand is left invariant under `Q(F)`. The relative
  truncations `Λ^{T,Q}φ`, `Λ^{T,Q}ψ` are left invariant under `Q(F)` (Library
  `relativeTruncation_rationalParabolic_mul`), `H_Q` is invariant by the previous item, and the
  Library theorems `tau_rationalParabolic_mul` and `tauHat_rationalParabolic_mul` give the
  invariance of `τ_Q^P(H_0(·) − T)` under `Q(F)` and of `τ̂_P(H_0(·) − T)` under `P(F) ⊇ Q(F)`.

## Measurability

* `ArthurTruncation.continuous_complexLinear_height`: `x ↦ L(H_0(x))` is continuous for every real
  linear map `L : 𝔞_0 → ℂ` (apply the Library theorem `continuous_linear_height` to `Re ∘ L` and
  `Im ∘ L`).
* `ArthurTruncation.measurable_tau_relative`: `x ↦ τ_{P_1}^{P_2}(H_0(x) − T)` is measurable. It is
  the indicator of a finite intersection of the open sets
  `{x : β((H_0(x) − T)_{P_1}) > 0}`, `β ∈ Δ_0^{P_2} ∖ Δ_0^{P_1}`.
* `ArthurTruncation.measurable_twistedPairingIntegrand`: for measurable `φ`, `ψ` that are left
  invariant under `N_R(F)` for every standard `R ⊆ Q`, the integrand is measurable: a product of
  the measurable relative truncations (`measurable_relativeTruncation` of the module
  `Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding`), of `e^{ω(H_Q(x))}` (continuous by
  the first item) and of the two truncation characters (the previous item and the Library theorem
  `measurable_tauHat_relative`).

## Integrals over `Q(F) \ G(𝔸)¹`

* `Langlands.Global.measurable_comp_out`: for a subgroup `Γ` of a group `H` and a measurable left `Γ`-invariant function `f` on `H` with values in any measurable space,
  `y ↦ f(y.out)` is measurable on `Γ \ H`; its composite with the projection `H → Γ \ H` is `f`
  by left invariance. The Library theorem `LeftCosetSpace.measurable_comp_out` is the case of
  `[0, ∞]`-valued functions.
* `ArthurTruncation.integrable_parabolicNormOneQuotientMeasure`: let `μ₁` be any Haar measure on
  `G(𝔸)¹` and `f` a measurable function on `G(𝔸)¹`, left invariant under `Q(F)`. If
  `∫⁻ ‖f(q.out)‖` over `Q(F) \ G(𝔸)¹` is finite for the quotient
  `LeftCosetSpace.haarQuotientMeasure` of the canonical Haar measure, then `q ↦ f(q.out)` is
  integrable for `parabolicNormOneQuotientMeasure … μ₁`, the measure used by
  `twistedTruncatedInnerProduct`. Indeed `μ₁ = s · haar` for the scalar `s = haarScalarFactor`, so
  the second quotient measure is `s` times the first.
* `ArthurTruncation.parabolicNormOneSubgroup_eq_familyParabolic`: for `S ⊆ Δ_0`, the subgroup
  `parabolicNormOneSubgroup i ν S` of `G(𝔸)¹` (the rational points of `G` lying in `P_S(F)`) equals
  `parabolicRationalNormOneSubgroup` of the parabolic `P_S` of the canonical standard parabolic
  family `StandardParabolicFamily.ofMaximalSplitTorus`. Both describe the rational points of `P_S`
  inside `G(𝔸)¹`; the proof uses the theorem `rationalImage_familyParabolic` of the module
  `Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding`. The
  identity lets one apply results stated for the parabolic subgroups of a standard parabolic family
  to the quotients `Q(F) \ G(𝔸)¹` occurring in `twistedTruncatedInnerProduct`.
