import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanRiemannSum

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
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
local notation "eF" => (Module.finrank ℚ F : ℝ)⁻¹

/-- A uniform bound on small translations, measured only at the infinite places. -/
def JordanTranslationBound (g : A → ℂ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ b : A in 𝓝 0, ∀ R : ℝ, 0 ≤ R →
    (∀ w : InfinitePlace F, ‖b.1 w‖ ≤ R) → ∀ y : A, ‖g (y - b) - g y‖ ≤ L * R

/-- Averaging a uniform translation bound over a compact space costs its total mass. -/
theorem jordanTranslationBound_integral {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (κ : Measure X) [IsFiniteMeasure κ]
    {f : A × X → ℂ} (hf : Continuous f)
    (h : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ b : A in 𝓝 0, ∀ R : ℝ, 0 ≤ R →
      (∀ w : InfinitePlace F, ‖b.1 w‖ ≤ R) → ∀ y : A, ∀ k : X, ‖f (y - b,k) - f (y,k)‖ ≤ L * R) :
    JordanTranslationBound F (fun y => ∫ k, f (y,k) ∂κ) := by
  obtain ⟨L,hL,hb⟩ := h
  have hi (y : A) : Integrable (fun k => f (y,k)) κ :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨L * κ.real univ,mul_nonneg hL measureReal_nonneg,?_⟩
  filter_upwards [hb] with b hb R hR hw y
  rw [← integral_sub (hi _) (hi _),mul_right_comm L]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall (hb R hR hw y))

private theorem small_contractions {U : Set A} (hU : U ∈ 𝓝 0) :
    ∀ᶠ b : A in 𝓝 0, (∀ r ∈ Icc (0 : ℝ≥0) 1, jordanContraction F r * b ∈ U) ∧
      ∀ w : InfinitePlace F, ‖b.1 w‖ ≤ 1 := by
  apply Eventually.and
  · apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r _
    have hf : Continuous (fun p : A × ℝ≥0 => jordanContraction F p.2 * p.1) :=
      ((continuous_jordanContraction F).comp continuous_snd).mul continuous_fst
    exact hf.continuousAt.eventually (by simp only [mul_zero]; exact hU)
  · apply eventually_all.mpr
    intro w
    have hf : Continuous (fun b : A => ‖b.1 w‖) := ((continuous_apply w).comp continuous_fst).norm
    exact hf.continuousAt.eventually (ge_mem_nhds (by change ‖(0 : InfiniteCompletion F w)‖ < 1; simp))

/-- Uniform representatives for small idèles, with the archimedean error
bounded by a constant times the degree root of the idèle norm. -/
theorem eventually_bounded_adele_representatives {U : Set A} (hU : U ∈ 𝓝 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : Ideles F in comap (fun t => (v t : ℝ≥0)) (𝓝 0),
      ∀ x : A, ∃ q : F, t.val * (d q + x) ∈ U ∧ ∀ w : InfinitePlace F,
        ‖(t.val * (d q + x)).1 w‖ ≤ B * ((v t : ℝ≥0) : ℝ) ^ eF := by
  let V := {b : A | (∀ r ∈ Icc (0 : ℝ≥0) 1, jordanContraction F r * b ∈ U) ∧
    ∀ w : InfinitePlace F, ‖b.1 w‖ ≤ 1}
  have hV : V ∈ 𝓝 (0 : A) := small_contractions F hU
  obtain ⟨W,hW,hsub⟩ := eventually_small_adele_representatives F hV
  obtain ⟨c,hc,hcw⟩ := NNReal.nhds_zero_basis.mem_iff.mp hW
  obtain ⟨a,ha,hac⟩ := exists_between hc
  let z : ℝ≥0ˣ := Units.mk0 a ha.ne'
  refine ⟨((a : ℝ) ^ eF)⁻¹,inv_nonneg.mpr (Real.rpow_nonneg (NNReal.coe_nonneg a) _),?_⟩
  filter_upwards [preimage_mem_comap (m := fun t : Ideles F => (v t : ℝ≥0))
    (gt_mem_nhds ha)] with t ht x
  let r := v t / z
  let s := IdeleAbsoluteValue.normSection F r
  let u := s⁻¹ * t
  have hu : v u = z := by
    rw [show u = s⁻¹ * t from rfl,map_mul,map_inv,show v s = r from
      IdeleAbsoluteValue.full_normSection F _]
    simp only [r,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  have huw : (v u : ℝ≥0) ∈ W := by rw [hu]; exact hcw hac
  obtain ⟨q,hq⟩ := hsub (show u ∈ (fun t : Ideles F => (v t : ℝ≥0)) ⁻¹' W from huw) x
  let b := u.val * (d q + x)
  have hb : b ∈ V := hq
  have hr : r.val ≤ 1 := by
    rw [show r = v t / z from rfl,Units.val_div_eq_div_val]
    exact (div_le_one ha).mpr (show (v t : ℝ≥0) < a from ht).le
  have he : t.val * (d q + x) = jordanContraction F r.val * b := by
    rw [jordanContraction_unit,show b = u.val * (d q + x) from rfl,← mul_assoc,← Units.val_mul]
    rw [show IdeleAbsoluteValue.normSection F r * u = t from mul_inv_cancel_left s t]
  refine ⟨q,?_,fun w => ?_⟩
  · rw [he]
    exact hb.1 r.val ⟨zero_le,hr⟩
  rw [he]
  change ‖PositiveRealIdeles.realEmbedding F w ((r.val ^ eF : ℝ≥0) : ℝ) * b.1 w‖ ≤ _
  rw [norm_mul,PositiveRealIdeles.norm_realEmbedding,abs_of_nonneg (NNReal.coe_nonneg _)]
  refine (mul_le_of_le_one_right (NNReal.coe_nonneg _) (hb.2 w)).trans_eq ?_
  rw [show r = v t / z from rfl,Units.val_div_eq_div_val,NNReal.div_rpow,NNReal.coe_div,
    NNReal.coe_rpow,NNReal.coe_rpow,div_eq_inv_mul]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
