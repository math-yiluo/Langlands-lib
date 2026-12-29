import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanTranslationBound

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Filter Set
open scoped _root_.Topology NNReal ENNReal Classical

variable (F : Type) [Field F] [NumberField F]
local notation "A" => Adeles F
local notation "d" => Global.diagonal F
local notation "v" => IdeleAbsoluteValue.full F
local notation "P" => principalAdeles F

private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
local notation "eF" => (Module.finrank ℚ F : ℝ)⁻¹
open private bound_jordanLatticeSum from Langlands.Covering.KazhdanPatterson.KPRankTwoJordanRiemannSum

/-- The natural scale of the archimedean translation when the idèle norm is small. -/
def jordanRootNorm (t : Ideles F) : ℝ := ((v t : ℝ≥0) : ℝ) ^ eF

theorem jordanRootNorm_nonneg (t : Ideles F) : 0 ≤ jordanRootNorm F t :=
  Real.rpow_nonneg (NNReal.coe_nonneg _) _

private theorem quantitative_majorant {f : A → ℂ} (hc : HasCompactSupport f)
    (h : JordanTranslationBound F f) : ∃ (g : A → ℝ) (B : ℝ),
    Continuous g ∧ HasCompactSupport g ∧ (∀ y, 0 ≤ g y) ∧ 0 ≤ B ∧
    ∀ᶠ t : Ideles F in comap (fun t => (v t : ℝ≥0)) (𝓝 0), ∀ x : A, ∃ a : F, ∀ y : A,
      ‖f (y - t.val * (d a + x)) - f y‖ ≤ B * jordanRootNorm F t * g y := by
  obtain ⟨L,hL,hb⟩ := h
  obtain ⟨V,hV,h0⟩ := exists_compact_mem_nhds (0 : A)
  let C := tsupport f ∪ (fun p : A × A => p.1 + p.2) '' (tsupport f ×ˢ V)
  have hC : IsCompact C := hc.union ((hc.prod hV).image (continuous_fst.add continuous_snd))
  obtain ⟨g,hg,_,hgc,hpos⟩ := exists_continuous_one_zero_of_isCompact hC isClosed_empty (by simp)
  obtain ⟨B,hB,ht⟩ := eventually_bounded_adele_representatives F (inter_mem h0 hb)
  refine ⟨g,L*B,g.continuous,hgc,fun y => (hpos y).1,mul_nonneg hL hB,?_⟩
  filter_upwards [ht] with t ht x
  obtain ⟨a,⟨ha,h⟩,hw⟩ := ht x
  let b := t.val * (d a + x)
  have hR := mul_nonneg hB (jordanRootNorm_nonneg F t)
  refine ⟨a,fun y => ?_⟩
  rw [mul_assoc L B]
  by_cases hy : y ∈ C
  · rw [hg hy,Pi.one_apply,mul_one]
    exact h _ hR hw y
  have hy' : f y = 0 := by
    by_contra h
    exact hy (Or.inl (subset_tsupport f h))
  have hb' : f (y - b) = 0 := by
    by_contra h
    exact hy (Or.inr ⟨(y-b,b),⟨subset_tsupport f h,ha⟩,sub_add_cancel y b⟩)
  change ‖f (y - b) - f y‖ ≤ _
  rw [hy',hb',sub_zero,norm_zero]
  exact mul_nonneg (mul_nonneg hL hR) (hpos y).1

variable (μ : Measure (Adeles F)) [IsAddHaarMeasure μ]
    {D : Set (Adeles F)} (hD : IsAddFundamentalDomain (principalAdeles F) D μ) (hvol : μ D = 1)
    {f : Adeles F → ℂ}
include hD hvol

/-- Degree-root error estimate for the full lattice sum. -/
theorem eventually_jordanLatticeSum_error (hf : Continuous f) (hc : HasCompactSupport f)
    (h : JordanTranslationBound F f) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t : Ideles F in comap (fun t => (v t : ℝ≥0)) (𝓝 0),
        ‖((v t : ℝ≥0) : ℝ) • jordanLatticeSum F f t 0 - ∫ y, f y ∂μ‖ ≤ C * jordanRootNorm F t := by
  obtain ⟨g,B,hg,hgc,hpos,hB,ht⟩ := quantitative_majorant F hc h
  refine ⟨B * ∫ y, g y ∂μ,mul_nonneg hB (integral_nonneg hpos),?_⟩
  filter_upwards [ht] with t ht
  let δ := B * jordanRootNorm F t
  have hv : 0 ≤ ((v t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  obtain ⟨hi,he⟩ := jordanLatticeSum_average F μ hD hf hc t
  obtain ⟨hi',he'⟩ := jordanLatticeSum_average F μ hD hg hgc t
  have hn : ‖∫ x in D, jordanLatticeSum F f t 0 - jordanLatticeSum F f t x ∂μ‖ ≤
      ∫ x in D, δ * jordanLatticeSum F g t x ∂μ := by
    apply norm_integral_le_of_norm_le (hi'.const_mul δ)
    exact Eventually.of_forall fun x => by
      obtain ⟨a,ha⟩ := ht x
      exact bound_jordanLatticeSum F hc hgc ha
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simp [hvol]⟩
  rw [integral_sub (integrable_const _) hi, setIntegral_const,measureReal_def,hvol,
    ENNReal.toReal_one,one_smul,integral_const_mul] at hn
  rw [← he,← smul_sub,norm_smul,Real.norm_of_nonneg hv]
  refine (mul_le_mul_of_nonneg_left hn hv).trans_eq ?_
  rw [smul_eq_mul] at he'
  rw [mul_left_comm,he']
  exact mul_right_comm B _ _

/-- Removing the origin preserves the error bound since the degree is at least one. -/
theorem eventually_jordanTheta_error (hf : Continuous f) (hc : HasCompactSupport f)
    (h : JordanTranslationBound F f) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t : Ideles F in comap (fun t => (v t : ℝ≥0)) (𝓝 0),
        ‖((v t : ℝ≥0) : ℝ) • jordanTheta F f t - ∫ y, f y ∂μ‖ ≤ C * jordanRootNorm F t := by
  obtain ⟨C,hC,ht⟩ := eventually_jordanLatticeSum_error F μ hD hvol hf hc h
  refine ⟨C + ‖f 0‖,add_nonneg hC (norm_nonneg _),?_⟩
  filter_upwards [ht,preimage_mem_comap (m := fun t : Ideles F => (v t : ℝ≥0))
    (gt_mem_nhds zero_lt_one)] with t ht hlt
  have hv : 0 ≤ ((v t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hv' : ((v t : ℝ≥0) : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (show (v t : ℝ≥0) < 1 from hlt).le
  have hd : 1 ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ F from Module.finrank_pos)
  rw [jordanTheta_eq_sub F hc,smul_sub,sub_right_comm,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ht ?_)
  rw [norm_smul,Real.norm_of_nonneg hv,mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hv hv' (inv_le_one_of_one_le₀ hd))
    (norm_nonneg _)

end Langlands.KazhdanPatterson.RankTwoMoments
