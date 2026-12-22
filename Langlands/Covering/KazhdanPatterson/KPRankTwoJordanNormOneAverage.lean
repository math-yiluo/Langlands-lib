import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanNormOneFibre

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.NormOneIdeleClass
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
local notation "I" => normOneIdeles F
local notation "Γ" => normOnePrincipal F
private local instance : Countable Fˣ := Units.val_injective.countable

private local instance : Countable (↥(normOnePrincipal F)) :=
  (jordanPrincipalEquiv F).surjective.countable

private local instance : MeasurableSpace (↥(normOneIdeles F)) := borel _
private local instance : BorelSpace (↥(normOneIdeles F)) := ⟨rfl⟩

variable (ν : Measure (↥(normOneIdeles F))) [IsHaarMeasure ν]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The norm-one integral at the idèle translate `t`, with its boundary weight. -/
def jordanNormOneAverage (f : A → E) (t : Ideles F) : E :=
  ((v t : ℝ≥0) : ℝ) • ∫ u : I, f (t.val * jordanNormOneValue F u) ∂ν

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrable_jordanNormOneValue {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f)
    (t : Ideles F) : Integrable (fun u => f (t.val * jordanNormOneValue F u)) ν := by
  have h := hc.comp_homeomorph (ContinuousAddEquiv.mulLeft t).toHomeomorph
  have hK := isCompact_preimage_jordanNormOneValue F h
  apply (hf.comp (continuous_const.mul (continuous_jordanNormOneValue F))).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact hK (fun _ hx => subset_tsupport _ hx)

private theorem normOne_unfold {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f) (t : Ideles F) :
    IntegrableOn (fun u : I => jordanTheta F f (t * u.val)) B ν ∧
      (∫ u : I in B, jordanTheta F f (t * u.val) ∂ν) =
        ∫ u : I, f (t.val * jordanNormOneValue F u) ∂ν := by
  let g := fun u => f (t.val * jordanNormOneValue F u)
  have hg : Integrable g ν := integrable_jordanNormOneValue F ν hf hc t
  have he : (fun u : I => jordanTheta F f (t * u.val)) =
      fun u : I => ∑' a : Γ, g (a.val * u) := by
    funext u
    rw [← (jordanPrincipalEquiv F).tsum_eq (fun a => g (a.val * u))]
    apply tsum_congr
    intro a
    change f ((t * u.val).val * d a.val) = f (t.val * (diagonalUnits F a * u.val).val)
    rw [mul_comm (diagonalUnits F a),Units.val_mul,Units.val_mul,mul_assoc]
    rfl
  rw [he]
  have hm (a : Γ) : AEStronglyMeasurable (fun u => g (a.val * u)) (ν.restrict B) :=
    ((measurePreserving_mul_left ν a.val).integrable_comp_of_integrable hg).aestronglyMeasurable.restrict
  have hs : (∑' a : Γ, ∫⁻ u in B, ‖g (a.val * u)‖ₑ ∂ν) ≠ ⊤ := by
    change (∑' a : Γ, ∫⁻ u in B, ‖g (a • u)‖ₑ ∂ν) ≠ ⊤
    rw [← hB.lintegral_eq_tsum'' (fun u => ‖g u‖ₑ)]
    exact hg.hasFiniteIntegral.ne
  constructor
  · refine ⟨AEStronglyMeasurable.tsum hm,?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum (fun a => (hm a).enorm)]
    exact lt_top_iff_ne_top.mpr hs
  · rw [integral_tsum hm hs]
    exact (hB.integral_eq_tsum'' g hg).symm

/-- The weighted norm-one integral tends to the additive integral at small idèle norm. -/
theorem tendsto_jordanNormOneAverage {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    (hν : ν B = 1) (μ : Measure A) [IsAddHaarMeasure μ] {D : Set A}
    (hD : IsAddFundamentalDomain P D μ) (hμ : μ D = 1)
    {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (jordanNormOneAverage F ν f) (comap (fun t => (v t : ℝ≥0)) (𝓝 0))
      (𝓝 (∫ y, f y ∂μ)) := by
  let R := ∫ y, f y ∂μ
  have : IsFiniteMeasure (ν.restrict B) := ⟨by simp [hν]⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.mp (tendsto_jordanTheta F μ hD hμ hf hc) (ε/2) (half_pos hε)
  obtain ⟨V,hV,hsub⟩ := h
  filter_upwards [preimage_mem_comap (m := fun t => (v t : ℝ≥0)) hV] with t ht
  have hu (u : I) : ‖((v t : ℝ≥0) : ℝ) • jordanTheta F f (t * u.val) - R‖ ≤ ε/2 := by
    have he : v (t * u.val) = v t := by rw [map_mul,show v u.val = 1 from u.property,mul_one]
    have hp : (v (t * u.val) : ℝ≥0) ∈ V := by rw [he]; exact ht
    have hv : dist (((v (t * u.val) : ℝ≥0) : ℝ) • jordanTheta F f (t * u.val)) R < ε/2 :=
      hsub (show t * u.val ∈ (fun t => (v t : ℝ≥0)) ⁻¹' V from hp)
    rw [he,dist_eq_norm] at hv
    exact hv.le
  obtain ⟨hi,he⟩ := normOne_unfold F ν hB hf hc t
  have hn := norm_integral_le_of_norm_le_const (μ := ν.restrict B)
    (f := fun u : I => ((v t : ℝ≥0) : ℝ) • jordanTheta F f (t * u.val) - R)
    (Eventually.of_forall hu)
  have hsi : Integrable (fun u : I => ((v t : ℝ≥0) : ℝ) • jordanTheta F f (t * u.val))
      (ν.restrict B) := hi.smul ((v t : ℝ≥0) : ℝ)
  rw [integral_sub hsi (integrable_const R),integral_smul,he,
    setIntegral_const,measureReal_def,hν,ENNReal.toReal_one,one_smul,
    measureReal_def,Measure.restrict_apply_univ,hν,ENNReal.toReal_one,mul_one] at hn
  rw [dist_eq_norm]
  exact hn.trans_lt (half_lt_self hε)

end Langlands.KazhdanPatterson.RankTwoMoments
