# The `Q`-term of Lapid's twisted integral in split coordinates

Module `Langlands.Global.AdelicTwistedPairingShellIntegral`.

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §5.2,
p.320) defines the `ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)` as a sum over the standard parabolic
subgroups `Q ⊆ P` of integrals over `Q(F) \ G(𝔸)¹` of

`Λ^{T,Q}φ(g) · conj(Λ^{T,Q}ψ(g)) · e^{⟨ω, H_Q(g)⟩} · τ_Q^P(H_0(g) − T) · τ̂_P(H_0(g) − T)`

(`ArthurTruncation.twistedPairingIntegrand`). In the proof of his Lemma 5 (2) (p.321) each of
these integrals is computed by integrating first over `M_Q(F) \ M_Q(𝔸)¹ × K` and then over the
split component `A_Q^G`. This module carries out the first part of that computation: it writes
the `Q`-term as an integral over the coroot coordinates `x` of `A_Q^G` and determines the form of
the inner integral as a function of `x`. Lapid gives no details; the statements are derived from
the results named below.

Throughout, `𝓕` is the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, `Q` is the standard parabolic subgroup
with `Δ_0^Q = SQ ⊆ Δ_0`, `b(x)` is the image in `G(𝔸)` of the point of the relative positive split
component of `Q` with coroot coordinates `x ∈ ℝ^{Δ_0 ∖ SQ}` (`relativeSplitPoint`,
`relativeSplitCoordinatesEquiv`), and `v(x) = ∑_α x_α (α^∨)_Q` (`relativeSplitVector`).

## The cut-off functions

Namespace `Langlands.GroupScheme.ArthurRelative`.

* `tau_congr_levelProjection`: `τ_{P_1}^{P_2}(H)` only depends on the projection of `H` to
  `𝔞_{P_1}` (`tau_eq`).
* `tauHat_congr_levelProjection`: for `J ⊆ J₁ ⊆ Δ_0`, `τ̂_{P_1}(H)` (`Δ_0^{P_1} = J₁`) only depends
  on the projection of `H` to `𝔞_P`, `Δ_0^P = J`. By `tauHat_eq` it is a condition on the weights
  `ϖ_β(H)`, `β ∈ Δ_0 ∖ J₁`, and `ϖ_β(H_P) = ϖ_β(H)` for `β ∉ J`
  (`weight_levelProjection_of_not_mem`).

## The integrand at the split points

Namespace `Langlands.Global.ArthurTruncation`.

* `levelProjection_height_splitPoint`: for `b` in the relative positive split component,
  `m ∈ M_Q(𝔸)¹` and `κ ∈ K`, the projection of `H_0(b m κ)` to `𝔞_Q` is `v(x(b))`. Indeed
  `H_0(b m κ) = v(x(b)) + H_0(m)` (`StandardParabolicFamily.minimalHeight_chart`), the first
  summand lies in `𝔞_Q` (`levelProjection_relativeSplitVector`), and `H_0(m)` lies in the span of
  the coroots of `SQ` because `m` has norm one (Library `minimalHeight_normOneLevi_mem`,
  `levelProjection_eq_zero_of_mem_corootSubspace`).
* `twistedPairingIntegrand_splitPoint`: hence, with `v = v(x(b))`,
  `integrand(b m κ) = Λ^{T,Q}φ(b m κ) conj(Λ^{T,Q}ψ(b m κ)) e^{⟨ω, v⟩} τ_Q^P(v − T) τ̂_P(v − T)`,
  by the two congruence lemmas above.

## Polynomial structure along the split component

* `splitLog SQ`: the linear map `x ↦ (v(x))_Q` from coroot coordinates to `Hom(X(P_Q), ℝ)`
  (`toCharacterDual` composed with `relativeSplitVector`).
* `exists_positiveSplitComponent_splitPoint`: `b(x(b))` is the image of a point `a` of the positive
  split component `A_Q` of `P_Q` (Library `relativeParabolicSplitPoint_mem`), and
  `log a = splitLog (x(b))` (`characterLog_eq_toCharacterDual_height`,
  `minimalHeight_relativeSplitPoint`).
* `exists_polynomial_relativeTruncation_mul_conj_splitPoint`: suppose that along `A_Q` the relative
  truncations have pure exponents: for every `y` there are polynomials `p_y`, `q_y` of degree at
  most `n` with `Λ^{T,Q}φ(a y) = a^κ p_y(log a)` and `Λ^{T,Q}ψ(a y) = a^{κ'} q_y(log a)` for all
  `a ∈ A_Q`. Then for every `y` there is a polynomial function `P` of degree at most `2n` on
  `ℝ^{Δ_0 ∖ SQ}` with
  `Λ^{T,Q}φ(b(x) y) conj(Λ^{T,Q}ψ(b(x) y)) = e^{⟨κ + conj κ', splitLog x⟩} P(x)` for all `x`;
  `P(x) = p_y(splitLog x) conj(q_y(splitLog x))` (`conj_parameterPower`, `polynomialFunctions_conj`,
  `mul_mem_pol`).

## The `Q`-term

* `splitCutoff SQ SP T x = τ_Q^P(v(x) − T) τ̂_P(v(x) − T)` and
  `splitPairing SQ T φ ψ x (m, κ) = Λ^{T,Q}φ(b(x) m κ) conj(Λ^{T,Q}ψ(b(x) m κ))`.
* `exists_twistedPairingIntegrand_splitIntegral`. There is `c > 0`, depending only on `Q`, such
  that for every `P ⊇ Q`, every `T` and `ω`, and all continuous functions `φ`, `ψ` on
  `U_Q(𝔸) M_Q(F) \ G(𝔸)` with pure exponents `κ`, `κ'` and degree at most `n` along `A_Q` as above:
  if `splitCutoff` is nonzero on some nonempty open set and the integrand of the `Q`-term is
  integrable on `Q(F) \ G(𝔸)¹` for the quotient of the Haar measure, then

  1. for **every** `x`, `splitPairing … x` is integrable on `M_Q(𝔸)¹ × K` for
     `StandardParabolicFamily.leviCompactMeasure`;
  2. there is a polynomial function `P̄` of degree at most `2n` with
     `∫ splitPairing … x = e^{⟨κ + conj κ', splitLog x⟩} P̄(x)` for all `x`;
  3. `∫_{Q(F) \ G(𝔸)¹} integrand = c ∫ δ(x) e^{⟨ω, v(x)⟩} splitCutoff(x) (∫ splitPairing … x) dx`,
     with `δ` the modular density in coroot coordinates (`relativeSplitCoordinateDensity`).

  Proof. The integrand is measurable and left invariant under `Q(F)`
  (`measurable_twistedPairingIntegrand`, `twistedPairingIntegrand_rationalParabolic_mul`) and
  under `U_Q(𝔸)` (`relativeTruncation_familyRadical_mul`, `height_familyRadical_mul`). So
  `StandardParabolicFamily.exists_integral_parabolicQuotient_eq_split` (module
  `Langlands.Global.AdelicParabolicQuotientSplitIntegral`) gives the constant `c`, the formula
  `∫_{Q(F) \ G(𝔸)¹} integrand = c ∫ δ(x) (∫ integrand(b(x) m κ) d(m, κ)) dx`, and the
  integrability of `(m, κ) ↦ integrand(b(x) m κ)` for almost every `x`. By
  `twistedPairingIntegrand_splitPoint`,
  `integrand(b(x) m κ) = splitPairing … x (m, κ) · e^{⟨ω, v(x)⟩} splitCutoff(x)`, which gives 3 and
  shows that `splitPairing … x` is integrable for almost every `x` in the open set where the
  cut-off does not vanish. By `exists_polynomial_relativeTruncation_mul_conj_splitPoint`,
  `splitPairing … x (m, κ) = e^{⟨κ + conj κ', splitLog x⟩} P_{(m,κ)}(x)` with polynomials of degree
  at most `2n`, so `Langlands.Analysis.integrable_and_integral_of_polynomial_family` (module
  `Langlands.Analysis.PolynomialEvaluationSpanning`) extends the integrability to every `x` and
  gives 2.
