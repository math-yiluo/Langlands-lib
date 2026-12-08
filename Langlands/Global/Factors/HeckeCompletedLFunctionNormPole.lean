import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal
import Langlands.Global.Factors.HeckeFiniteEpsilon
import Langlands.AnthropicFLT.Theorems.Thm_FrobeniusDensity_primeSum_toReal_add_log_isBigO
import Langlands.AnthropicFLT.Definitions.Def_NumberField_PrimeNormSums

/-!
# The pole at `0` of the completed L-function of the idele norm

Let `χ` be the idele norm `x ↦ ‖x‖`, viewed as a Hecke character, and `Λ` its completed L-function
(`HeckeCharacter.IsCompletedLFunction`); its finite Euler product is the Dedekind zeta function
`ζ_K(s + 1)`. The reciprocal `Q(t) = ∏_v (1 - N(v)^(-1-t))` of the finite Euler product tends to
`0` as `t → 0⁺`, because the prime sum `∑_v N(v)^(-1-t)` grows like `-log t`
(`FrobeniusDensity.primeSum_toReal_add_log_isBigO`). Consequently every function continuous at `0`
that agrees near `0` with `1/Λ` wherever `Λ` is holomorphic vanishes at `0`: `Λ` has a pole at `0`.
-/

noncomputable section

universe u

namespace Langlands.Global

open NumberField IsDedekindDomain Filter Topology Set Asymptotics
open Langlands.Global.CompletionPadic
open scoped NNReal

variable {K : Type u} [Field K] [NumberField K]

namespace HeckeEulerProduct

variable {χ : HeckeCharacter K}
  (hχ : ∀ x : Ideles K,
    ((χ.onIdeles x : ℂˣ) : ℂ) = (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ))
include hχ

/-- The idele norm is unramified at every finite place. -/
theorem isUnramifiedAt_of_eq_norm (v : FinitePlace K) : χ.IsUnramifiedAt v := by
  intro a ha
  have hval (b : (FiniteCompletion K v)ˣ) :
      ((χ.finiteComponent v b : ℂˣ) : ℂ) = ((‖b.val‖ : ℝ) : ℂ) := by
    have := hχ (finiteIdeleInclusion K v b)
    rw [IdeleAbsoluteValue.coe_full_finiteIdeleInclusion] at this
    exact this
  rw [Submonoid.mem_units_iff] at ha
  have hle (b : FiniteCompletion K v) (hb : b ∈ Submonoid.ofClass (v.adicCompletionIntegers K)) :
      ‖b‖ ≤ 1 :=
    (mem_integers_iff v b).mp ((HeckeFunctionalEquation.mem_localIntegers_iff v b).mpr hb)
  have h1 : ‖a.val‖ ≤ 1 := hle _ ha.1
  have h2 : ‖(a⁻¹ : (FiniteCompletion K v)ˣ).val‖ ≤ 1 := hle _ ha.2
  have hmul : ‖a.val‖ * ‖(a⁻¹ : (FiniteCompletion K v)ˣ).val‖ = 1 := by
    rw [← norm_mul, Units.mul_inv, norm_one]
  have hnorm : ‖a.val‖ = 1 := by
    nlinarith [norm_nonneg a.val, norm_nonneg (a⁻¹ : (FiniteCompletion K v)ˣ).val]
  ext
  rw [hval a, hnorm]
  simp

/-- For the idele norm, the coefficient of the inverse Euler product at a real point `t` is
`N(v)^(-(1 + t))`. -/
theorem coeff_ofReal_of_eq_norm (v : FinitePlace K) (t : ℝ) :
    coeff χ v t = (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + t)) : ℝ) : ℂ) := by
  have hcond := HeckeFunctionalEquation.multiplicativeConductor_eq_zero_of_isUnramifiedAt χ v
    (isUnramifiedAt_of_eq_norm hχ v)
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have hval : ((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit
      (topologicalData v)) : ℂˣ) : ℂ) = (((Ideal.absNorm v.asIdeal : ℝ)⁻¹ : ℝ) : ℂ) := by
    have := hχ (finiteIdeleInclusion K v
      (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)))
    rw [IdeleAbsoluteValue.coe_full_finiteIdeleInclusion, norm_uniformizerUnit] at this
    exact this
  have hsv : LocalFactor.PadicAbelian.spectralVariable (topologicalData v) (t : ℂ) =
      ((Real.exp (-t * Real.log (Ideal.absNorm v.asIdeal : ℝ)) : ℝ) : ℂ) := by
    rw [LocalFactor.PadicAbelian.spectralVariable, residueCardinality_eq, Complex.ofReal_exp]
    push_cast
    ring_nf
  unfold coeff
  split_ifs
  rw [hval, hsv, ← Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_def_of_pos hN, show (Ideal.absNorm v.asIdeal : ℝ)⁻¹ =
    Real.exp (-Real.log (Ideal.absNorm v.asIdeal : ℝ)) by rw [Real.exp_neg, Real.exp_log hN],
    ← Real.exp_add]
  ring_nf

/-- For the idele norm and real `t > 0`, `‖Q(t)‖ ≤ exp(-∑_v N(v)^(-(1 + t)))`, since every
factor `1 - N(v)^(-(1 + t))` lies in `[0, 1]` and `1 - a ≤ exp(-a)`. -/
theorem norm_inverseEulerProduct_le_of_eq_norm {t : ℝ} (ht : 0 < t) :
    ‖inverseEulerProduct χ t‖ ≤
      Real.exp (-∑' v : FinitePlace K, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + t))) := by
  have hnorm : ∀ x : Ideles K,
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (1 : ℝ) := by
    intro x
    rw [hχ x, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (NNReal.coe_nonneg _)]
  have hβ := norm_finiteComponent_uniformizer_of_norm_onIdeles hnorm
  have hsβ : 1 < 1 + ((t : ℂ)).re := by simp [ht]
  have hp := hasProd_one_sub_coeff hβ hsβ
  have hs : HasSum (fun v : FinitePlace K ↦ -(Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + t)))
      (-∑' v : FinitePlace K, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + t))) :=
    (summable_absNorm_rpow (by linarith : (1 : ℝ) < 1 + t)).hasSum.neg
  refine le_of_tendsto_of_tendsto' ((continuous_norm.tendsto _).comp hp)
    ((Real.continuous_exp.tendsto _).comp hs) fun S ↦ ?_
  simp only [Function.comp_apply, Real.exp_sum]
  refine (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_)
  rw [coeff_ofReal_of_eq_norm hχ v t, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have h1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + t)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le) (by linarith)
  rw [abs_of_nonneg (by linarith)]
  linarith [Real.add_one_le_exp (-(Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + t)))]

/-- For the idele norm, `Q(t) → 0` as `t → 0⁺`: the prime sum `∑_v N(v)^(-(1 + t))` is
`-log t + O(1)`, so `‖Q(t)‖ ≤ C t`. -/
theorem tendsto_inverseEulerProduct_of_eq_norm :
    Tendsto (fun t : ℝ ↦ inverseEulerProduct χ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (FrobeniusDensity.primeSum_toReal_add_log_isBigO K).bound
  have hshift : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Ioi] at ht ⊢
      linarith
  refine squeeze_zero_norm' (a := fun t ↦ t * Real.exp C) ?_ ?_
  · filter_upwards [hshift.eventually hC, self_mem_nhdsWithin] with t htC ht
    have ht' : (0 : ℝ) < t := ht
    have hS : (FrobeniusDensity.primeSum K (1 + t)).toReal =
        ∑' v : FinitePlace K, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + t)) :=
      NumberField.PrimeNormSum.primeSum_toReal (1 + t)
    rw [hS, show 1 + t - 1 = t by ring, norm_one, mul_one, Real.norm_eq_abs] at htC
    refine (norm_inverseEulerProduct_le_of_eq_norm hχ ht').trans ?_
    rw [show t * Real.exp C = Real.exp (Real.log t + C) by rw [Real.exp_add, Real.exp_log ht']]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp htC).1])
  · have : Tendsto (fun t : ℝ ↦ t * Real.exp C) (𝓝 0) (𝓝 (0 * Real.exp C)) :=
      tendsto_id.mul_const _
    simpa using this.mono_left nhdsWithin_le_nhds

end HeckeEulerProduct

namespace HeckeCharacter

open HeckeEulerProduct

/-- The completed L-function `Λ` of the idele norm has a pole at `0`: a function `c` that is
continuous at `0` and agrees near `0` with `1/Λ` wherever `Λ` is holomorphic vanishes at `0`.
Indeed `1/Λ(t) = D(t) Q(t)` for real `t > 0` with `D` entire, and `Q(t) → 0` as `t → 0⁺`. -/
theorem IsCompletedLFunction.eq_zero_of_eq_inv_of_eq_norm {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ)
    (hχ : ∀ x : Ideles K,
      ((χ.onIdeles x : ℂˣ) : ℂ) = (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ))
    {c : ℂ → ℂ} (hc : ContinuousAt c 0)
    (hcΛ : ∀ᶠ s in 𝓝 0, AnalyticAt ℂ Λ s → c s = (Λ s)⁻¹) : c 0 = 0 := by
  have hnorm : ∀ x : Ideles K,
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (1 : ℝ) := by
    intro x
    rw [hχ x, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (NNReal.coe_nonneg _)]
  obtain ⟨D, hD, hid⟩ :=
    hΛ.exists_mul_mul_eq_one (norm_finiteComponent_uniformizer_of_norm_onIdeles hnorm)
  have hmer : MeromorphicAt Λ 0 := hΛ.1 0 (mem_univ 0)
  have hreal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Complex.continuous_ofReal.tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show (0 : ℝ) < t from ht))
  have hreal' : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    hreal.mono_right nhdsWithin_le_nhds
  have han : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AnalyticAt ℂ Λ (t : ℂ) :=
    hreal.eventually hmer.eventually_analyticAt
  have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), D t * inverseEulerProduct χ t = c t := by
    filter_upwards [han, hreal'.eventually hcΛ, self_mem_nhdsWithin] with t hΛt hct ht
    have ht' : (0 : ℝ) < t := ht
    have hsβ : 1 < 1 + ((t : ℂ)).re := by simp [ht']
    rw [hct hΛt]
    exact eq_inv_of_mul_eq_one_right (hid (t : ℂ) hsβ hΛt)
  have hlim₁ : Tendsto (fun t : ℝ ↦ D t * inverseEulerProduct χ t) (𝓝[>] 0) (𝓝 (D 0 * 0)) :=
    ((hD.continuous.tendsto 0).comp hreal').mul (tendsto_inverseEulerProduct_of_eq_norm hχ)
  have hlim₂ : Tendsto (fun t : ℝ ↦ c t) (𝓝[>] 0) (𝓝 (c 0)) := hc.tendsto.comp hreal'
  rw [mul_zero] at hlim₁
  exact (tendsto_nhds_unique (hlim₁.congr' heq) hlim₂).symm

end HeckeCharacter

variable (K) in
/-- The pole at `0` of the completed L-function of the idele norm of `K`, stated for
reciprocals: if `Λ` is a completed L-function of the Hecke character `χ = ‖·‖`, then every
function `c` continuous at `0` that agrees near `0` with `1/Λ` wherever `Λ` is holomorphic
vanishes at `0`. -/
abbrev HeckeCompletedLFunctionNormPole : Prop :=
  ∀ (χ : HeckeCharacter K) (Λ : ℂ → ℂ), χ.IsCompletedLFunction Λ →
    (∀ x : Ideles K,
      ((χ.onIdeles x : ℂˣ) : ℂ) = (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
    ∀ c : ℂ → ℂ, ContinuousAt c 0 → (∀ᶠ s in 𝓝 0, AnalyticAt ℂ Λ s → c s = (Λ s)⁻¹) →
      c 0 = 0

theorem heckeCompletedLFunctionNormPole : HeckeCompletedLFunctionNormPole K :=
  fun _ _ hΛ hχ _ hc hcΛ ↦ hΛ.eq_zero_of_eq_inv_of_eq_norm hχ hc hcΛ

end Langlands.Global
