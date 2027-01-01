import Langlands.Covering.KazhdanPatterson.KPJointJordanAnnulus
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanAdditiveZero
import Langlands.Global.RankinSelberg.AdelicDiagonalUnipotentModulus
import Langlands.Global.AdeleQuotientCompactProof

/-! # Change of variables in a truncated Jordan primitive -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Filter Set Metric
open scoped _root_.Topology NNReal ENNReal Classical Pointwise

variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "A" => Adeles F
local notation "L" => InfiniteCompletion F w
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : ProperSpace (InfiniteCompletion F w) := by
  let : NontriviallyNormedField (InfiniteCompletion F w) :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  exact ProperSpace.of_locallyCompactSpace (InfiniteCompletion F w)
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (InfiniteCompletion F w) :=
  infiniteCompletion_secondCountableTopology F w
local notation "P" => infiniteProjection F w

open Langlands.Global.RankinSelbergGlobal.AdelicDiagonalUnipotentModulus
local notation "J" => jordanInsert F w
local notation "D" => jordanDilation F w
local notation "B" => ball (0 : L) 1
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
private local instance : (𝓝[≠] (0 : InfiniteCompletion F w)).NeBot := by
  let : NontriviallyNormedField (InfiniteCompletion F w) :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  infer_instance
variable (ρ : Measure (Adeles F)) [IsAddHaarMeasure ρ]
    (σ : Measure (InfiniteCompletion F w)) [IsAddHaarMeasure σ]

include σ in
theorem ae_infiniteProjection_ne_zero : ∀ᵐ x ∂ρ, P x ≠ 0 := by
  have hp := (continuous_infiniteProjection F w).measurable
  have hm : MeasurableSet {p : A × L | P (p.1 + J p.2) ≠ 0} :=
    (measurableSet_eq_fun (hp.comp (measurable_fst.add
      ((continuous_jordanInsert F w).measurable.comp measurable_snd))) measurable_const).compl
  have h : ∀ᵐ x ∂ρ, ∀ᵐ z ∂σ, P (x + J z) ≠ 0 := by
    refine Eventually.of_forall fun x => ?_
    filter_upwards [σ.ae_ne (-P x)] with z hz
    rw [map_add,infiniteProjection_jordanInsert]
    exact fun e => hz (eq_neg_of_add_eq_zero_right e)
  obtain ⟨z,hz⟩ := ((ae_ae_comm (p := fun x z => P (x + J z) ≠ 0) hm).mp h).exists
  rw [← map_add_right_eq_self ρ (J z)]
  exact (ae_map_iff (p := fun x => P x ≠ 0) (f := fun x => x + J z)
    (measurable_id.add measurable_const).aemeasurable (measurableSet_eq_fun hp measurable_const).compl).mpr hz

theorem infiniteProjection_jordanDilation (z : L) : P (D z) = z := Pi.mulSingle_eq_same w z

theorem integral_jordanDilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : L} (hz : z ≠ 0) (g : A → E) :
    (∫ x, g (D z * x) ∂ρ) = (‖z‖ ^ w.mult)⁻¹ • ∫ y, g y ∂ρ := by
  have : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let u := Units.mk0 z hz
  let e := ContinuousAddEquiv.mulLeft (infiniteIdeleInclusion F w u)
  have hs := addEquivAddHaarChar_smul_map ρ e
  have hχ : addEquivAddHaarChar e = ‖z‖₊ ^ w.mult :=
    (addEquivAddHaarChar_mulLeft_eq_full F _).trans (jordanArchNorm F w u)
  rw [hχ] at hs
  have he : ρ.map e = (‖z‖₊ ^ w.mult)⁻¹ • ρ := by
    conv_rhs => rw [← hs, inv_smul_smul₀ (pow_ne_zero _ (nnnorm_ne_zero_iff.mpr hz))]
  change (∫ x, g (e.toHomeomorph x) ∂ρ) = _
  rw [← e.toHomeomorph.measurableEmbedding.integral_map g, show ρ.map e.toHomeomorph = _ from he,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_pow, coe_nnnorm]

/-- Evaluate the test after dilation, with both original radius bounds. -/
def jordanDilationCut (R : ℝ) (f : A → ℂ) (p : L × A) : ℂ :=
  if ‖p.1‖ < 1 ∧ ‖P p.2‖ < R then f (D p.1 * p.2) else 0

/-- After changing the additive variable, the second radius scales with the first. -/
def jordanAnnulusCut (R : ℝ) (f : A → ℂ) (p : L × A) : ℂ :=
  (‖p.1‖ ^ w.mult)⁻¹ • (if ‖p.1‖ < 1 ∧ ‖P p.2‖ < ‖p.1‖ * R then f p.2 else 0)

local notation "Q" => jordanDilationCut F w
local notation "G" => jordanAnnulusCut F w

private theorem dilation_reconstruct (z : L) (x : A) :
    D z * x + J (P x - P (D z * x)) = x := by
  refine Prod.ext ?_ (by change 1 * x.2 + 0 = _; simp)
  funext v
  change Pi.mulSingle w z v * x.1 v + Pi.single w (x.1 w - Pi.mulSingle w z w * x.1 w) v = x.1 v
  by_cases h : v = w
  · subst v
    simp
  · simp [Pi.mulSingle_eq_of_ne h, Pi.single_eq_of_ne h]

theorem integrable_jordanDilationCut (R : ℝ) {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (Q R f) (σ.prod ρ) := by
  let U := {p : L × A | ‖p.1‖ < 1 ∧ ‖P p.2‖ < R}
  have hu : MeasurableSet U := (measurableSet_lt measurable_fst.norm measurable_const).inter
    (measurableSet_lt ((continuous_infiniteProjection F w).measurable.comp measurable_snd).norm measurable_const)
  let k := fun q : L × A => q.2 + J (q.1 - P q.2)
  let V := k '' (closedBall (0 : L) R ×ˢ tsupport f)
  have hk : Continuous k := continuous_snd.add ((continuous_jordanInsert F w).comp
    (continuous_fst.sub ((continuous_infiniteProjection F w).comp continuous_snd)))
  have hv : IsCompact V := ((isCompact_closedBall _ _).prod hc.isCompact).image hk
  let T := closedBall (0 : L) 1 ×ˢ V
  have ht : IsCompact T := (isCompact_closedBall _ _).prod hv
  have h : Continuous (fun p : L × A => f (D p.1 * p.2)) :=
    hf.comp (((continuous_jordanDilation F w).comp continuous_fst).mul continuous_snd)
  have hi : IntegrableOn (Q R f) T (σ.prod ρ) := by
    have he : Q R f = U.indicator (fun p => f (D p.1 * p.2)) := by
      funext p
      simp only [U,Set.indicator, Set.mem_ofPred_eq,jordanDilationCut]
    rw [he]
    exact (h.continuousOn.integrableOn_compact ht).indicator hu
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  rintro ⟨z,x⟩ hp
  change (if ‖z‖ < 1 ∧ ‖P x‖ < R then f (D z * x) else 0) ≠ 0 at hp
  split at hp
  · next hzx =>
      have hy := subset_tsupport f hp
      exact ⟨mem_closedBall_zero_iff.mpr hzx.1.le, (P x,D z * x),
        ⟨mem_closedBall_zero_iff.mpr hzx.2.le,hy⟩,dilation_reconstruct F w z x⟩
  · exact (hp rfl).elim

private theorem dilation_cut_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (f : A → ℂ) (φ : ℂ → E) (hφ : ∀ (t : ℝ), 0 ≤ t → ∀ x, φ (t • x) = t • φ x)
    {z : L} (hz : z ≠ 0) :
    (∫ x, φ (Q R f (z,x)) ∂ρ) = ∫ y, φ (G R f (z,y)) ∂ρ := by
  let g := fun y : A => if ‖z‖ < 1 ∧ ‖P y‖ < ‖z‖ * R then f y else 0
  have he (x : A) : Q R f (z,x) = g (D z * x) := by
    simp only [jordanDilationCut,g,map_mul,infiniteProjection_jordanDilation,norm_mul,
      mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hz)]
  have h (y : A) : φ (G R f (z,y)) = (‖z‖ ^ w.mult)⁻¹ • φ (g y) := hφ _ (by positivity) _
  simp_rw [he, h, integral_smul]
  exact integral_jordanDilation F w ρ hz (φ ∘ g)

theorem integrable_jordanAnnulusCut (R : ℝ) {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (G R f) (σ.prod ρ) := by
  have hm : MeasurableSet {p : L × A | ‖p.1‖ < 1 ∧ ‖P p.2‖ < ‖p.1‖ * R} :=
    (measurableSet_lt measurable_fst.norm measurable_const).inter
      (measurableSet_lt ((continuous_infiniteProjection F w).measurable.comp measurable_snd).norm
        (measurable_fst.norm.mul measurable_const))
  have hgm : Measurable (G R f) := (measurable_fst.norm.pow_const w.mult).inv.smul
    (Measurable.ite hm (hf.measurable.comp measurable_snd) measurable_const)
  refine (integrable_prod_iff hgm.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun z => ?_,?_⟩
  · have hms : MeasurableSet {y : A | ‖z‖ < 1 ∧ ‖P y‖ < ‖z‖ * R} :=
      (measurable_prodMk_left hm)
    apply (((hf.integrable_of_hasCompactSupport (μ := ρ) hc).indicator hms).smul (‖z‖ ^ w.mult)⁻¹).congr
    refine Eventually.of_forall fun y => ?_
    by_cases h : ‖z‖ < 1 ∧ ‖P y‖ < ‖z‖ * R <;>
      simp only [Pi.smul_apply,Set.indicator,Set.mem_ofPred_eq,jordanAnnulusCut,h,ite_false]
  · apply (integrable_jordanDilationCut F w ρ σ R hf hc).integral_norm_prod_left.congr
    filter_upwards [σ.ae_ne 0] with z hz
    exact dilation_cut_slice F w ρ R f norm (fun t ht x => by rw [norm_smul,Real.norm_of_nonneg ht,smul_eq_mul]) hz

theorem integral_jordanDilationCut (R : ℝ) {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ x, ∫ z, Q R f (z,x) ∂σ ∂ρ) = ∫ x, ∫ z, G R f (z,x) ∂σ ∂ρ := by
  have hi := integrable_jordanDilationCut F w ρ σ R hf hc
  have hj := integrable_jordanAnnulusCut F w ρ σ R hf hc
  rw [← integral_prod_symm _ hi, ← integral_prod_symm _ hj, integral_prod _ hi, integral_prod _ hj]
  refine integral_congr_ae ?_
  filter_upwards [σ.ae_ne 0] with z hz
  exact dilation_cut_slice F w ρ R f id (fun _ _ _ => rfl) hz

end Langlands.KazhdanPatterson.RankTwoMoments
