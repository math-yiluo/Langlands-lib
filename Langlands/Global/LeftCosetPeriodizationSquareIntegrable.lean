import Langlands.Global.LeftCosetPeriodizationUnfolding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # A square-integral estimate for periodization -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

open EisensteinConstantTerm (AmbientCosets)

variable {H : Type*} [Group H]

/-- Sum a nonnegative function over the cosets of `Λ` in `Γ`. -/
def nonnegativePeriodization (Λ Γ : Subgroup H) (f : H → ℝ≥0∞) (x : H) : ℝ≥0∞ :=
  ∑' c : AmbientCosets Γ Λ, f ((c.out : Γ).val * x)

theorem nonnegativePeriodization_mul_left (Λ Γ : Subgroup H) {f : H → ℝ≥0∞}
    (hf : ∀ l ∈ Λ, ∀ x, f (l * x) = f x) (γ : Γ) (x : H) :
    nonnegativePeriodization Λ Γ f (γ.val * x) = nonnegativePeriodization Λ Γ f x :=
  EisensteinConstantTerm.tsum_out_mul_left hf γ.property x

variable [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]

theorem measurable_nonnegativePeriodization (Λ Γ : Subgroup H)
    (hΓ : IsDiscrete (Γ : Set H)) {f : H → ℝ≥0∞} (hf : Measurable f) :
    Measurable (nonnegativePeriodization Λ Γ f) := by
  let : Countable Γ := countable_of_isDiscrete Γ hΓ
  exact Measurable.tsum fun c => hf.comp (measurable_const_mul (c.out : Γ).val)

/-- Unfolding for nonnegative functions, with both quotient measures induced by `μ`. -/
theorem lintegral_nonnegativePeriodization_eq (Λ Γ : Subgroup H) (hle : Λ ≤ Γ)
    (hΓ : IsDiscrete (Γ : Set H)) (μ : Measure H) [μ.IsMulLeftInvariant]
    {f : H → ℝ≥0∞} (hf : Measurable f) (hinv : ∀ l ∈ Λ, ∀ x, f (l * x) = f x) :
    ∫⁻ q : LeftCosetSpace Γ, nonnegativePeriodization Λ Γ f q.out
      ∂discreteQuotientMeasure Γ hΓ μ =
    ∫⁻ q : LeftCosetSpace Λ, f q.out ∂discreteQuotientMeasure Λ (hΓ.mono hle) μ := by
  let T := fundamentalDomain Γ hΓ
  let ρ (c : AmbientCosets Γ Λ) : H := (c.out : Γ).val
  let : Countable Γ := countable_of_isDiscrete Γ hΓ
  have hT : MeasurableSet T := measurableSet_fundamentalDomain Γ hΓ
  have hT' := fundamentalDomain_unique Γ hΓ
  have hρ_mem (c : AmbientCosets Γ Λ) : ρ c ∈ Γ := c.out.property
  have hρ : ∀ x ∈ Γ, ∃! c, x * (ρ c)⁻¹ ∈ Λ :=
    RankinSelbergGlobal.Unfolding.existsUnique_cosetRep Λ Γ
  have hS : IsFundamentalDomain Λ (⋃ c, ρ c • T) μ :=
    EisensteinConstantTerm.isFundamentalDomain_iUnion_smul hle hT hT' ρ hρ_mem hρ μ
  change (∫⁻ q : LeftCosetSpace Γ, nonnegativePeriodization Λ Γ f q.out
    ∂quotientMeasure Γ μ T) = _
  rw [EisensteinConstantTerm.lintegral_out_eq Γ (measurable_nonnegativePeriodization Λ Γ hΓ hf)
    (nonnegativePeriodization_mul_left Λ Γ hinv),
    discreteQuotientMeasure_eq Λ (hΓ.mono hle) μ hS,
    EisensteinConstantTerm.lintegral_out_eq Λ hf (fun l => hinv l.val l.property)]
  have hdisj := RankinSelbergGlobal.Unfolding.pairwise_disjoint_smul (Λ := Λ) hT' ρ hρ_mem hρ
  change (∫⁻ x in T, ∑' c, f (ρ c * x) ∂μ) = ∫⁻ x in ⋃ c, ρ c • T, f x ∂μ
  rw [lintegral_iUnion (fun c => hT.const_smul (ρ c)) hdisj,
    lintegral_tsum (f := fun c x => f (ρ c * x))
      (fun c => (hf.comp (measurable_const_mul (ρ c))).aemeasurable)]
  refine tsum_congr fun c => ?_
  have hpre : (fun x : H => ρ c * x) ⁻¹' (ρ c • T) = T := by
    ext x
    simp [mem_smul_set_iff_inv_smul_mem]
  conv_lhs => rw [← hpre]
  exact (measurePreserving_mul_left μ (ρ c)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_mulLeft (ρ c)) f (ρ c • T)

private theorem sq_tsum_le_tsum_indicator_mul {ι : Type*} (s : Set ι)
    (hfin : (∑' i, s.indicator (fun _ => (1 : ℝ≥0∞)) i) ≠ ∞)
    (a : ι → ℝ≥0) (ha : ∀ i ∉ s, a i = 0) :
    (∑' i, (a i : ℝ≥0∞)) ^ 2 ≤
      (∑' i, s.indicator (fun _ => (1 : ℝ≥0∞)) i) * ∑' i, (a i : ℝ≥0∞) ^ 2 := by
  classical
  rw [← tsum_subtype] at hfin ⊢
  have hs : s.Finite := by
    rw [ENNReal.tsum_set_one] at hfin
    exact encard_ne_top_iff.mp fun h => hfin (by simp [h])
  let : Fintype s := hs.fintype
  have hsum (n : ℕ) (hn : n ≠ 0) :
      (∑' i : ι, (a i : ℝ≥0∞) ^ n) = ∑ i : s, (a i.val : ℝ≥0∞) ^ n := by
    calc
      _ = ∑' i : s, (a i.val : ℝ≥0∞) ^ n := by
        rw [tsum_subtype s (fun i => (a i : ℝ≥0∞) ^ n)]
        exact tsum_congr fun i => by
          by_cases hi : i ∈ s
          · simp [hi]
          · simp [hi, ha i hi, zero_pow hn]
      _ = _ := tsum_fintype _
  have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ≥0) (Finset.univ : Finset s)
    (r := fun i => a i.val) (f := fun _ => 1) (g := fun i => a i.val ^ 2)
    (fun _ _ => zero_le) (fun _ _ => zero_le) (fun _ _ => by rw [one_mul])
  rw [show (∑' i, (a i : ℝ≥0∞)) = ∑ i : s, (a i.val : ℝ≥0∞) by
    simpa only [pow_one] using hsum 1 one_ne_zero, hsum 2 (by decide), tsum_fintype]
  exact_mod_cast hsq

/-- The square integral of the absolute periodization is bounded by the unfolded square
integral weighted by the number of cosets in a band containing the support. -/
def PeriodizationSquareIntegralBound (Λ Γ : Subgroup H) (hle : Λ ≤ Γ)
    (hΓ : IsDiscrete (Γ : Set H)) (μ : Measure H) (B : Set H) (f : H → ℂ) : Prop :=
    (∫⁻ q : LeftCosetSpace Γ, nonnegativePeriodization Λ Γ (fun x => ‖f x‖ₑ) q.out ^ 2
        ∂discreteQuotientMeasure Γ hΓ μ) ≤
      ∫⁻ q : LeftCosetSpace Λ,
        nonnegativePeriodization Λ Γ (B.indicator fun _ => 1) q.out * ‖f q.out‖ₑ ^ 2
        ∂discreteQuotientMeasure Λ (hΓ.mono hle) μ

theorem periodizationSquareIntegralBound (Λ Γ : Subgroup H) (hle : Λ ≤ Γ)
    (hΓ : IsDiscrete (Γ : Set H)) (μ : Measure H) [μ.IsMulLeftInvariant]
    {B : Set H} (hB : MeasurableSet B) (hBinv : ∀ l ∈ Λ, ∀ x, l * x ∈ B ↔ x ∈ B)
    {f : H → ℂ} (hf : Measurable f) (hfinv : ∀ l ∈ Λ, ∀ x, f (l * x) = f x)
    (hsupp : ∀ x ∉ B, f x = 0)
    (hcount : ∀ x, nonnegativePeriodization Λ Γ (B.indicator fun _ => 1) x ≠ ∞) :
    PeriodizationSquareIntegralBound Λ Γ hle hΓ μ B f := by
  classical
  let N := nonnegativePeriodization Λ Γ (B.indicator fun _ => 1)
  let w (x : H) := N x * ‖f x‖ₑ ^ 2
  have hNinv (γ : Γ) (x : H) : N (γ.val * x) = N x := nonnegativePeriodization_mul_left Λ Γ
    (f := B.indicator fun _ => 1) (fun l hl x => by
      simp only [Set.indicator]
      rw [if_congr (hBinv l hl x) rfl rfl]) γ x
  have hNm : Measurable N :=
    measurable_nonnegativePeriodization Λ Γ hΓ (measurable_const.indicator hB)
  have hwm : Measurable w := hNm.mul (hf.enorm.pow_const 2)
  have hwinv : ∀ l ∈ Λ, ∀ x, w (l * x) = w x := fun l hl x => by
    have hNl : N (l * x) = N x := hNinv ⟨l, hle hl⟩ x
    dsimp only [w]
    rw [hNl, hfinv l hl x]
  change (∫⁻ q : LeftCosetSpace Γ, nonnegativePeriodization Λ Γ _ q.out ^ 2
    ∂discreteQuotientMeasure Γ hΓ μ) ≤ ∫⁻ q : LeftCosetSpace Λ, w q.out
      ∂discreteQuotientMeasure Λ (hΓ.mono hle) μ
  rw [← lintegral_nonnegativePeriodization_eq Λ Γ hle hΓ μ hwm hwinv]
  refine lintegral_mono fun q => ?_
  let ρ (c : AmbientCosets Γ Λ) : H := (c.out : Γ).val
  let s := {c | ρ c * q.out ∈ B}
  have hcount_eq : (∑' c, s.indicator (fun _ => (1 : ℝ≥0∞)) c) = N q.out := by
    exact tsum_congr fun c => by simp [s, Set.indicator, ρ]
  have hterm (c : AmbientCosets Γ Λ) : w (ρ c * q.out) = N q.out * ‖f (ρ c * q.out)‖ₑ ^ 2 :=
    congrArg (fun t => t * ‖f (ρ c * q.out)‖ₑ ^ 2) (hNinv c.out q.out)
  change (∑' c, ‖f (ρ c * q.out)‖ₑ) ^ 2 ≤ ∑' c, w (ρ c * q.out)
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← hcount_eq]
  simpa only [enorm] using sq_tsum_le_tsum_indicator_mul s
    (by rw [hcount_eq]; exact hcount q.out) (fun c => ‖f (ρ c * q.out)‖₊)
    (fun c hc => by rw [hsupp _ hc, nnnorm_zero])

end Langlands.Global.LeftCosetSpace
