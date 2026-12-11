import Langlands.Analysis.HolomorphicSystemInnerGrowth

/-! # Clearing logarithmic poles on the full polydisc -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiply a logarithmic descent by a uniform monomial of degree `m + 2` in
each coordinate and extend it by zero on the coordinate divisors. -/
def clearedLogarithmicDescent (m : ℕ) (F : (ι → ℂ) → E) : (ι → ℂ) → E :=
  extendVanishingPolydisc (fun z => coordinateMonomial m z • logarithmicDescent F z)

theorem clearedLogarithmicDescent_of_mem {m : ℕ} {F : (ι → ℂ) → E} {r : ι → ℝ}
    {z : ι → ℂ} (hz : z ∈ puncturedPolydisc r) :
    clearedLogarithmicDescent m F z =
      coordinateMonomial (m + 2) z • logarithmicDescent F z := by
  rw [clearedLogarithmicDescent, extendVanishingPolydisc_of_mem hz, ← mul_smul, mul_comm]
  simp only [coordinateMonomial, pow_add, Finset.prod_mul_distrib]

/-- One pole order works on the whole polydisc when the exponential rate
is fixed on the inner logarithmic domains. -/
theorem exists_holomorphic_monomial_logarithmicDescent_of_uniformGrowth
    {F : (ι → ℂ) → E} {r : ι → ℝ} (hr : ∀ i, r i ≤ 0)
    (hF : DifferentiableOn ℂ F (logarithmicDomain r))
    (hperiod : ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ, F (w + logarithmicPeriod n) = F w)
    (hgrowth : HasUniformLogarithmicGrowthRate r F) :
    ∃ (m : ℕ) (Q : (ι → ℂ) → E), DifferentiableOn ℂ Q (logarithmicPolydisc r) ∧
      EqOn Q (fun z => coordinateMonomial m z • logarithmicDescent F z)
        (puncturedPolydisc r) := by
  obtain ⟨K, hK⟩ := hgrowth
  obtain ⟨m, hm⟩ := exists_nat_ge K
  refine ⟨m + 2, clearedLogarithmicDescent m F, ?_, fun _ hz =>
    clearedLogarithmicDescent_of_mem hz⟩
  have hQ (s : ι → ℝ) (hs : ∀ i, s i < r i) :
      DifferentiableOn ℂ (clearedLogarithmicDescent m F) (logarithmicPolydisc s) := by
    obtain ⟨C, hC, hCs⟩ := hK s hs
    have hsub : puncturedPolydisc s ⊆ puncturedPolydisc r := fun _ hz i =>
      ⟨(hz i).1, (hz i).2.trans (Real.exp_lt_exp.mpr (hs i))⟩
    have hP := (differentiable_coordinateMonomial m).differentiableOn.smul
      (differentiableOn_logarithmicDescent hF hperiod)
    exact differentiableOn_extendVanishingPolydisc (hP.mono hsub) hC
      (norm_monomial_smul_logarithmicDescent_le (fun i => (hs i).le.trans (hr i)) hC hm hCs)
  intro z hz
  let t (i : ι) := (‖z i‖ + Real.exp (r i)) / 2
  let s (i : ι) := Real.log (t i)
  have ht (i : ι) : 0 < t i := by dsimp [t]; positivity
  have hs (i : ι) : s i < r i := by
    apply (Real.log_lt_iff_lt_exp (ht i)).mpr
    have hi := hz i
    dsimp [t]
    linarith
  have hzs : z ∈ logarithmicPolydisc s := fun i => by
    change ‖z i‖ < Real.exp (Real.log (t i))
    rw [Real.exp_log (ht i)]
    have hi := hz i
    dsimp [t]
    linarith
  have hd := (hQ s hs z hzs).differentiableAt ((isOpen_logarithmicPolydisc s).mem_nhds hzs)
  exact hd.differentiableWithinAt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A bound with a fixed rate on inner domains gives the holomorphic
monodromy amplitude on the full polydisc. -/
theorem exists_holomorphic_logarithmicMonodromyAmplitude_of_uniformGrowth [DecidableEq ι]
    {ev : (ι → ℂ) → V →L[ℂ] E} {r : ι → ℝ} (hr : ∀ i, r i ≤ 0)
    {χ : ι → ℂ} {N : ι → V →L[ℂ] V} {d : ι → ℕ}
    (hcomm : ∀ i j, Commute (N i) (N j)) (hN : ∀ i, N i ^ d i = 0)
    (hev : DifferentiableOn ℂ ev (logarithmicDomain r))
    (htranslate : ∀ w ∈ logarithmicDomain r, ∀ i : ι,
      ev (w + logarithmicPeriod (Pi.single i 1)) =
        (ev w).comp (monodromyBlockPower (χ i) (N i) (d i) 1))
    (hgrowth : HasUniformLogarithmicGrowthRate r ev) :
    ∃ (m : ℕ) (Q : (ι → ℂ) → V →L[ℂ] E),
      DifferentiableOn ℂ Q (logarithmicPolydisc r) ∧
      ∀ w ∈ logarithmicDomain r, (Q (coordinateExp w)).comp
        (monodromyTuplePower χ N d hcomm (logarithmicPeriodParameter w)) =
          coordinateMonomial m (coordinateExp w) • ev w := by
  obtain ⟨K, hK⟩ := hgrowth
  obtain ⟨D, a, hD, htuple⟩ := exists_norm_logarithmicMonodromyAmplitude_le ev χ N d hcomm
  let F := logarithmicMonodromyAmplitude ev χ N d hcomm
  have hperiod : ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ, F (w + logarithmicPeriod n) = F w :=
    fun _ hw n => logarithmicMonodromyAmplitude_periodic hcomm hN htranslate hw n
  have hbound : HasUniformLogarithmicGrowthRate r F := by
    refine ⟨K + a, fun s hs => ?_⟩
    obtain ⟨C, hC, hCs⟩ := hK s hs
    refine ⟨C * D, mul_nonneg hC hD, fun w hw him => ?_⟩
    refine ((htuple w him).trans (mul_le_mul_of_nonneg_right (hCs w hw him)
      (mul_nonneg hD (Real.exp_pos _).le))).trans_eq ?_
    rw [add_mul, Real.exp_add]
    ring
  obtain ⟨m, Q, hQ, hQeq⟩ := exists_holomorphic_monomial_logarithmicDescent_of_uniformGrowth hr
    (differentiableOn_logarithmicMonodromyAmplitude hcomm hev) hperiod hbound
  refine ⟨m, Q, hQ, fun w hw => ?_⟩
  rw [hQeq (mapsTo_coordinateExp r hw)]
  change (coordinateMonomial m (coordinateExp w) • (logarithmicDescent F (coordinateExp w))).comp
    (monodromyTuplePower χ N d hcomm (logarithmicPeriodParameter w)) = _
  rw [logarithmicDescent_coordinateExp hperiod hw,
    ContinuousLinearMap.smul_comp, logarithmicMonodromyAmplitude_comp hcomm hN]

end Langlands.Analysis
