import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanCoverOrbit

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
open scoped Pointwise
variable (χ : Ideles F →* ℂ)
    (hχ : Continuous χ) (hn : ∀ t, ‖χ t‖ = 1) (hp : ∀ a, χ (diagonalUnits F a) = 1)
    (hχ₁ : ∃ u : (↥(normOneIdeles F)), χ u.val ≠ 1)
local notation "ψ" => (fun u : (↥I) => χ (Subtype.val u))

include hp hχ₁ in
theorem jordanTwist_fundamental_integral {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν) :
    (∫ u : I in B, χ u.val ∂ν) = 0 := by
  obtain ⟨t,ht⟩ := hχ₁
  have he : (∫ u : I in B, χ u.val ∂ν) = χ t.val * (∫ u : I in B, χ u.val ∂ν) := by
    have hi (g : Γ) (x : I) : ψ (g • x) = ψ x := by
      obtain ⟨a,rfl⟩ := (jordanPrincipalEquiv F).surjective g
      change χ (diagonalUnits F a * x.val) = χ x.val
      rw [map_mul,hp,one_mul]
    refine (hB.setIntegral_eq (hB.smul_of_comm t) hi).trans ?_
    refine ((measurePreserving_smul t ν).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (ψ) B).trans ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => map_mul χ t.val x.val)
  by_contra h
  exact ht (mul_right_cancel₀ h (he.symm.trans (one_mul _).symm))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Norm-one boundary average weighted by a character of the idèles. -/
def jordanTwistedAverage (f : A → E) (t : Ideles F) : E :=
  ((v t : ℝ≥0) : ℝ) • ∫ u : I, χ u.val • f (t.val * jordanNormOneValue F u) ∂ν

include hχ hn in
omit [CompleteSpace E] in
theorem integrable_jordanTwistedValue {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f)
    (t : Ideles F) : Integrable (fun u : I => χ u.val • f (t.val * jordanNormOneValue F u)) ν :=
  (integrable_jordanNormOneValue F ν hf hc t).bdd_smul (φ := ψ) 1
    (hχ.comp continuous_subtype_val).aestronglyMeasurable (Eventually.of_forall fun _ => (hn _).le)

include hχ hn hp in
private theorem twisted_unfold {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f) (t : Ideles F) :
    IntegrableOn (fun u : I => χ u.val • jordanTheta F f (t * u.val)) B ν ∧
      (∫ u : I in B, χ u.val • jordanTheta F f (t * u.val) ∂ν) =
        ∫ u : I, χ u.val • f (t.val * jordanNormOneValue F u) ∂ν := by
  let g := fun u : I => χ u.val • f (t.val * jordanNormOneValue F u)
  have hg : Integrable g ν := integrable_jordanTwistedValue F ν χ hχ hn hf hc t
  have he : (fun u : I => χ u.val • jordanTheta F f (t * u.val)) =
      fun u : I => ∑' a : Γ, g (a.val * u) := by
    funext u
    rw [← (jordanPrincipalEquiv F).tsum_eq (fun a => g (a.val * u)),jordanTheta,
      ← tsum_const_smul'']
    apply tsum_congr
    intro a
    change χ u.val • f ((t * u.val).val * d a.val) =
      χ (diagonalUnits F a * u.val) • f (t.val * (diagonalUnits F a * u.val).val)
    rw [map_mul,hp,one_mul,mul_comm (diagonalUnits F a),Units.val_mul,Units.val_mul,mul_assoc]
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

include hχ hn hp hχ₁ in
/-- A nontrivial norm-one character removes the constant term of the theta limit. -/
theorem tendsto_jordanTwistedAverage {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    (hν : ν B = 1) (μ : Measure A) [IsAddHaarMeasure μ] {D : Set A}
    (hD : IsAddFundamentalDomain P D μ) (hμ : μ D = 1)
    {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (jordanTwistedAverage F ν χ f) (comap (fun t => (v t : ℝ≥0)) (𝓝 0)) (𝓝 0) := by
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
  obtain ⟨hi,he⟩ := twisted_unfold F ν χ hχ hn hp hB hf hc t
  let w := ((v t : ℝ≥0) : ℝ)
  have hs : Integrable (fun u : I => χ u.val • R) (ν.restrict B) :=
    (integrable_const R).bdd_smul (φ := ψ) 1 (hχ.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun u => (hn _).le)
  have hbound (u : I) :
      ‖w • (χ u.val • jordanTheta F f (t * u.val)) - χ u.val • R‖ ≤ ε/2 := by
    rw [smul_comm w,← smul_sub,norm_smul,hn,one_mul]
    exact hu u
  have he' := norm_integral_le_of_norm_le_const (μ := ν.restrict B)
    (f := fun u : I => w • (χ u.val • jordanTheta F f (t * u.val)) - χ u.val • R)
    (Eventually.of_forall hbound)
  have hiw : Integrable (fun u : I => w • (χ u.val • jordanTheta F f (t * u.val)))
      (ν.restrict B) := hi.smul w
  rw [integral_sub hiw hs,integral_smul,he,integral_smul_const,
    jordanTwist_fundamental_integral F ν χ hp hχ₁ hB,zero_smul,sub_zero,
    measureReal_def,Measure.restrict_apply_univ,hν,ENNReal.toReal_one,mul_one] at he'
  rw [dist_zero_right]
  exact he'.trans_lt (half_lt_self hε)

end Langlands.KazhdanPatterson.RankTwoMoments
