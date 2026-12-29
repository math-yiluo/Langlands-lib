import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanQuantitativeRiemann
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanLogShell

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
open private twisted_unfold from Langlands.Covering.KazhdanPatterson.KPRankTwoJordanTwistedAverage
local notation "eF" => (Module.finrank ℚ F : ℝ)⁻¹

/-- The weighted character average at logarithmic height `s`. -/
def jordanMellinDensity (f : A → ℂ) (s : ℝ) : ℂ :=
  jordanTwistedAverage F ν χ f (splitIdele F s)

include hχ hn hp hχ₁ in
/-- Averaging against the nontrivial character leaves only the Riemann sum error. -/
theorem eventually_jordanTwistedAverage_le {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    (hν : ν B = 1) {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h : JordanTranslationBound F f) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t : Ideles F in comap (fun t => (v t : ℝ≥0)) (𝓝 0),
        ‖jordanTwistedAverage F ν χ f t‖ ≤ C * jordanRootNorm F t := by
  obtain ⟨μ,D,_,hD,hμ⟩ := exists_jordanAdeleHaar F
  obtain ⟨C,hC,V,hV,hsub⟩ := eventually_jordanTheta_error F μ hD hμ hf hc h
  refine ⟨C,hC,?_⟩
  let R := ∫ y, f y ∂μ
  have : IsFiniteMeasure (ν.restrict B) := ⟨by simp [hν]⟩
  filter_upwards [preimage_mem_comap (m := fun t => (v t : ℝ≥0)) hV] with t ht
  have hu (u : I) : ‖((v t : ℝ≥0) : ℝ) • jordanTheta F f (t * u.val) - R‖ ≤ C * jordanRootNorm F t := by
    have he : v (t * u.val) = v t := by rw [map_mul,show v u.val = 1 from u.property,mul_one]
    have hw : (v (t * u.val) : ℝ≥0) ∈ V := by rw [he]; exact ht
    have hv := hsub (show t * u.val ∈ (fun t => (v t : ℝ≥0)) ⁻¹' V from hw)
    simpa only [Set.mem_ofPred_eq,jordanRootNorm,he] using hv
  obtain ⟨hi,he⟩ := twisted_unfold F ν χ hχ hn hp hB hf hc t
  let w := ((v t : ℝ≥0) : ℝ)
  have hs : Integrable (fun u : I => χ u.val • R) (ν.restrict B) :=
    (integrable_const R).bdd_smul (φ := ψ) 1 (hχ.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun u => (hn _).le)
  have hbound (u : I) :
      ‖w • (χ u.val • jordanTheta F f (t * u.val)) - χ u.val • R‖ ≤ C * jordanRootNorm F t := by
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
  exact he'

include hχ hn hp hχ₁ in
/-- The log density has exponential decay at the negative end. -/
theorem eventually_jordanMellinDensity_le {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    (hν : ν B = 1) {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h : JordanTranslationBound F f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atBot,
      ‖jordanMellinDensity F ν χ f s‖ ≤ C * Real.exp (eF * s) := by
  obtain ⟨C,hC,V,hV,hsub⟩ := eventually_jordanTwistedAverage_le F ν χ hχ hn hp hχ₁ hB hν hf hc h
  have he (s : ℝ) : ((v (splitIdele F s) : ℝ≥0) : ℝ) = Real.exp s := by
    rw [splitIdele,IdeleAbsoluteValue.full_normSection,PositiveRealTorus.coe_expUnit]
  have ht : Tendsto (fun s => (v (splitIdele F s) : ℝ≥0)) atBot (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa only [he,NNReal.coe_zero] using Real.tendsto_exp_atBot
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually hV] with s hs
  have hu := hsub (show splitIdele F s ∈ (fun t => (v t : ℝ≥0)) ⁻¹' V from hs)
  rw [Set.mem_ofPred_eq,jordanRootNorm,he,← Real.exp_mul,mul_comm s] at hu
  exact hu

end Langlands.KazhdanPatterson.RankTwoMoments
