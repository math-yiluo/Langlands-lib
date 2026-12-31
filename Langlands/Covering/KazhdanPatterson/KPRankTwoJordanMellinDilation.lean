import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanShiftLimit

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.NormOneIdeleClass Langlands.Global.AdelicGroupPoints
open Filter Set
open scoped _root_.Topology NNReal ENNReal Classical
variable (F : Type) [Field F] [NumberField F]
local notation "I" => normOneIdeles F
local notation "v" => IdeleAbsoluteValue.full F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : LocallyCompactSpace (Ideles F) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology (Ideles F) := by
  have : SecondCountableTopology (Adeles F)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
local notation "A" => Adeles F

variable [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ] (χ : Ideles F →* ℂ)
local notation "M" => jordanIdeleMeasure F μ

/-- The character including the absolute value in the Jordan orbital measure. -/
def jordanMellinFactor : Ideles F →* ℂ where
  toFun t := (((v t : ℝ≥0) : ℝ) : ℂ) * χ t
  map_one' := by simp
  map_mul' x y := by simp only [map_mul,Units.val_mul,NNReal.coe_mul,Complex.ofReal_mul]; ring

omit [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)] in
theorem jordanMellinFactor_ne_zero (t : Ideles F) : jordanMellinFactor F χ t ≠ 0 :=
  ((Group.isUnit t).map (jordanMellinFactor F χ)).ne_zero

/-- At finite height, dilation translates the cutoff by half the log norm. -/
theorem jordanTwistedMellin_dilate (g : A → ℂ) (t : Ideles F) (r : ℝ) :
    jordanMellinFactor F χ t * jordanTwistedMellin F μ χ (fun y => g (t.val * y)) r =
      jordanTwistedMellin F μ χ g (r + (-(splitLog F t) / 2)) := by
  have hv : Measurable (fun u => (v u : ℝ≥0)) :=
    (Units.continuous_val.comp (v).continuous).measurable
  simp only [jordanTwistedMellin,jordanIdeleMeasure,integral_withDensity_eq_integral_smul hv]
  rw [← integral_const_mul]
  conv_rhs => rw [← integral_mul_left_eq_self _ t]
  apply integral_congr_ae
  filter_upwards with u
  have he : -(2 * (r + (-(splitLog F t) / 2))) ≤ splitLog F (t*u) ↔ -(2*r) ≤ splitLog F u := by
    rw [splitLog_mul]
    constructor <;> intro h <;> linarith
  simp only [he,jordanMellinFactor,MonoidHom.coe_mk,OneHom.coe_mk,map_mul,Units.val_mul,
    NNReal.smul_def,Complex.real_smul,NNReal.coe_mul,Complex.ofReal_mul]
  split <;> ring

variable {g : Adeles F → ℂ}
    (hχ : Continuous χ) (hn : ∀ t, ‖χ t‖ = 1) (hp : ∀ a, χ (diagonalUnits F a) = 1)
    (hχ₁ : ∃ u : (↥(normOneIdeles F)), χ u.val ≠ 1) (hs : ∀ s, χ (splitIdele F s) = 1)

include hχ hn hp hχ₁ hs

/-- A fixed translation of the Mellin cutoff has vanishing effect. -/
theorem tendsto_jordanTwistedMellin_add_sub (hg : Continuous g) (hc : HasCompactSupport g) (c : ℝ) :
    Tendsto (fun r => jordanTwistedMellin F μ χ g (r+c) - jordanTwistedMellin F μ χ g r)
      atTop (𝓝 0) := by
  let f : A × Unit → ℂ := fun p => g p.1
  have hf : Continuous f := hg.comp continuous_fst
  have hf' : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.prod (isCompact_univ (X := Unit)))
    exact fun p h => ⟨subset_tsupport g h,mem_univ _⟩
  let κ := Measure.dirac ()
  have ht := tendsto_jordanTwistedIntegral_sub F hχ hn hp hχ₁ hs μ κ
    (continuous_const (y := -(2*c))) (continuous_const (y := 0)) hf hf'
  have he (a r : ℝ) : jordanTwistedIntegral F μ κ χ (fun _ => -(2*a)) f r =
      jordanTwistedMellin F μ χ g (r+a) := by
    have : SFinite (M) := by unfold jordanIdeleMeasure; infer_instance
    have hi := integrable_jordanTwistedCutoff F μ κ hχ (continuous_const (y := -(2*a))) hf hf' r
    rw [jordanTwistedIntegral,integral_prod _ hi,jordanTwistedMellin]
    apply integral_congr_ae
    filter_upwards with t
    rw [show -(2 * (r+a)) = -(2*a) - 2*r by ring]
    simp [κ,jordanTwistedCutoff,jordanArchCutoff,f,mul_ite]
  have he₀ (r : ℝ) : jordanTwistedIntegral F μ κ χ (fun _ => 0) f r =
      jordanTwistedMellin F μ χ g r := by simpa using he 0 r
  simpa only [he,he₀] using ht

/-- The twisted Mellin integral transforms by the inverse of the weighted character
up to an error tending to zero, without assuming convergence of the integral. -/
theorem tendsto_jordanTwistedMellin_dilate_sub (hg : Continuous g) (hc : HasCompactSupport g)
    (t : Ideles F) :
    Tendsto (fun r => jordanMellinFactor F χ t * jordanTwistedMellin F μ χ
      (fun y => g (t.val * y)) r - jordanTwistedMellin F μ χ g r) atTop (𝓝 0) := by
  simp_rw [jordanTwistedMellin_dilate]
  exact tendsto_jordanTwistedMellin_add_sub F μ χ hχ hn hp hχ₁ hs hg hc _

end Langlands.KazhdanPatterson.RankTwoMoments
