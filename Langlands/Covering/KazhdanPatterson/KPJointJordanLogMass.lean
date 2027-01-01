import Langlands.Covering.KazhdanPatterson.KPJointJordanDilationIntegral
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanPeriodLimit

/-! # A logarithmic integral for the Jordan primitive mass -/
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
local notation "D" => jordanDilation F w
local notation "B" => ball (0 : L) 1
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
variable (ρ : Measure (Adeles F)) [IsAddHaarMeasure ρ]
    (σ : Measure (InfiniteCompletion F w)) [IsAddHaarMeasure σ]
local notation "Q" => jordanDilationCut F w
local notation "G" => jordanAnnulusCut F w

/-- The local logarithm multiplied by a test function on the adeles. -/
def jordanLogWeight (g : A → ℂ) (x : A) : ℂ := jordanLocalLog F w (P x) • g x

local notation "W" => jordanLogWeight F w

omit [NumberField F] in
theorem jordan_ball_volume_pos : 0 < σ.real (B) :=
  ENNReal.toReal_pos (measure_ball_pos σ _ one_pos).ne' measure_ball_lt_top.ne

private theorem annulus_slice {R : ℝ} (hR : 0 < R) {g : A → ℂ}
    (hr : ∀ x, g x ≠ 0 → ‖P x‖ < R) :
    (fun x => ∫ z, G R g (z,x) ∂σ) =ᵐ[ρ] fun x =>
      σ.real (B) • (Real.log (R ^ w.mult) • g x - W g x) := by
  filter_upwards [ae_infiniteProjection_ne_zero F w ρ σ] with x hx
  by_cases h : g x = 0
  · simp [jordanAnnulusCut,jordanLogWeight,h]
  have he := integral_jordan_annulus F w σ hR hx (hr x h).le (g x)
  rw [← integral_indicator measurableSet_ball,sub_smul] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : ‖z‖ < 1 <;>
    simp [jordanAnnulusCut,Set.indicator,mem_ball,dist_zero_right,hz]

/-- The annulus computation also controls the logarithmic singularity at zero. -/
theorem jordanDilationCut_log {R : ℝ} (hR : 0 < R) {g : A → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) (hr : ∀ x, g x ≠ 0 → ‖P x‖ < R) :
    Integrable (W g) ρ ∧ (∫ x, ∫ z, Q R g (z,x) ∂σ ∂ρ) =
      σ.real (B) • (Real.log (R ^ w.mult) • (∫ x, g x ∂ρ) - ∫ x, W g x ∂ρ) := by
  have hs := annulus_slice F w ρ σ hR hr
  have hi := (integrable_jordanAnnulusCut F w ρ σ R hg hc).integral_prod_right.congr hs
  have hj := (integrable_fun_smul_iff (jordan_ball_volume_pos F w σ).ne' _).mp hi
  have hk : Integrable (fun x => Real.log (R ^ w.mult) • g x) ρ :=
    (hg.integrable_of_hasCompactSupport (μ := ρ) hc).smul (Real.log (R ^ w.mult))
  have hw : Integrable (W g) ρ := by
    refine (hk.sub hj).congr (Eventually.of_forall fun x => ?_)
    exact sub_sub_cancel _ _
  refine ⟨hw,?_⟩
  rw [integral_jordanDilationCut F w ρ σ R hg hc, integral_congr_ae hs, integral_smul,
    integral_sub hk hw, integral_smul]

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Adeles F × X → ℂ}

omit [T2Space X] in
private theorem compact_slice (hc : HasCompactSupport f) (k : X) :
    HasCompactSupport (fun x => f (x,k)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst)
  exact fun x hx => ⟨(x,k),subset_tsupport f hx,rfl⟩

/-- Integration in the additive variable removes the truncation constant by
archimedean cancellation. The normalization uses the open unit ball. -/
theorem integral_jordanArchPrimitive_log (hf : Continuous f) (hc : HasCompactSupport f)
    (h : JordanArchCancellation F w σ f) (k : X) :
    Integrable (W (fun x => f (x,k))) ρ ∧
    (∫ x, jordanArchPrimitive F w σ f (x,k) ∂ρ) =
      σ.real (B) • ∫ x, W (fun y => f (y,k)) x ∂ρ := by
  let g : A → ℂ := fun x => f (x,k)
  let p : A → ℂ := fun x => jordanArchPrimitive F w σ f (x,k)
  have hg : Continuous g := hf.comp (continuous_id.prodMk continuous_const)
  have hg' : HasCompactSupport g := compact_slice F hc k
  have hp : HasCompactSupport p := compact_slice F (hasCompactSupport_jordanArchPrimitive F w σ hc h) k
  obtain ⟨r,hr⟩ := (hg'.isCompact.union hp.isCompact).bddAbove_image
    (continuous_infiniteProjection F w).norm.continuousOn
  let R := max r 0 + 1
  have hR : 0 < R := by unfold R; linarith [le_max_right r (0 : ℝ)]
  have hm (x : A) (hx : x ∈ tsupport g ∪ tsupport p) : ‖P x‖ < R :=
    (hr (mem_image_of_mem _ hx)).trans_lt ((le_max_left r 0).trans_lt (lt_add_one _))
  have he (x : A) : jordanArchPrimitive F w σ f (x,k) = -(∫ z, Q R g (z,x) ∂σ) := by
    by_cases hx : ‖P x‖ < R
    · unfold jordanArchPrimitive
      rw [← integral_indicator measurableSet_ball]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [Set.indicator,mem_ball,dist_zero_right,jordanDilationCut,hx,g]
    · have hz : p x = 0 := by
        by_contra hn
        exact hx (hm x (Or.inr (subset_tsupport p hn)))
      change p x = _
      simp [hz,jordanDilationCut,hx]
  obtain ⟨hw,heq⟩ := jordanDilationCut_log F w ρ σ hR hg hg' (fun x hx =>
    hm x (Or.inl (subset_tsupport g hx)))
  have h0 : (∫ x, g x ∂ρ) = 0 := integral_eq_zero_of_jordanArchCancellation F w ρ σ h k
    (hg.integrable_of_hasCompactSupport hg')
  refine ⟨hw,?_⟩
  simp_rw [he]
  rw [integral_neg,heq,h0,smul_zero,zero_sub,smul_neg,neg_neg]

include σ in
theorem integrable_jordanLogWeight {g : A → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (W g) ρ := by
  obtain ⟨r,hr⟩ := hc.isCompact.bddAbove_image (continuous_infiniteProjection F w).norm.continuousOn
  have hR : 0 < max r 0 + 1 := by linarith [le_max_right r (0 : ℝ)]
  refine (jordanDilationCut_log F w ρ σ hR hg hc ?_).1
  exact fun x hx => (hr (mem_image_of_mem _ (subset_tsupport g hx))).trans_lt
    ((le_max_left r 0).trans_lt (lt_add_one _))

section Product
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (κ : Measure X)

/-- The local logarithm acts in the additive coordinate, leaving the compact
parameter unchanged. -/
def jordanLogMass (f : A × X → ℂ) : ℂ :=
  ∫ p, (jordanLocalLog F w (P p.1) : ℂ) * f p ∂(ρ.prod κ)

include σ in
omit [T2Space X] in
theorem integrable_jordanLogMass [IsFiniteMeasure κ] (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun p => (jordanLocalLog F w (P p.1) : ℂ) * f p) (ρ.prod κ) := by
  obtain ⟨b,hb,_,hbc,_⟩ := exists_continuous_one_zero_of_isCompact
    (hc.isCompact.image continuous_fst) isClosed_empty (by simp)
  have hi := integrable_jordanLogWeight F w ρ σ (Complex.continuous_ofReal.comp b.continuous)
    (hbc.comp_left Complex.ofReal_zero)
  obtain ⟨M,hM⟩ := (hc.isCompact_range hf).bddAbove_image continuous_norm.continuousOn
  refine ((hi.comp_fst κ).smul_bdd M hf.aestronglyMeasurable
    (Eventually.of_forall fun p => hM (mem_image_of_mem _ (mem_range_self p)))).congr ?_
  refine Eventually.of_forall fun p => ?_
  by_cases h : f p = 0
  · simp [h]
  have he : b p.1 = 1 := hb (mem_image_of_mem _ (subset_tsupport f h))
  simp [jordanLogWeight,he,Complex.real_smul]

theorem integral_integral_jordanArchPrimitive [IsFiniteMeasure κ]
    (hf : Continuous f) (hc : HasCompactSupport f) (h : JordanArchCancellation F w σ f) :
    (∫ k, ∫ x, jordanArchPrimitive F w σ f (x,k) ∂ρ ∂κ) = σ.real (B) • jordanLogMass F w ρ κ f := by
  unfold jordanLogMass
  rw [integral_prod_symm _ (integrable_jordanLogMass F w ρ σ κ hf hc), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simpa only [jordanLogWeight,Complex.real_smul] using
    (integral_jordanArchPrimitive_log F w ρ σ hf hc h k).2

end Product

open Langlands.Global.GeneralLinearGroupPoints
local notation "H" => AdelicGL.determinantNormOne F 2
local notation "K₀" => jordanCompact F
private local instance : T2Space (H) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : T2Space (↥K₀) := Topology.IsEmbedding.subtypeVal.t2Space
variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne F 2)] (μK : Measure (↥(jordanCompact F)))
    [IsFiniteMeasure μK]
private local instance : SecondCountableTopology (↥K₀) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (↥K₀) := inferInstanceAs (BorelSpace {x : H // x ∈ K₀})

/-- The primitive mass is a single integral with the logarithmic weight of
the distinguished place, scaled by the volume of its open unit ball. -/
theorem jordanPrimitiveMass_eq_log {u : A × (↥K₀) → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) (h : JordanArchCancellation F w σ u) :
    jordanPrimitiveMass μK w σ ρ u = σ.real (B) • jordanLogMass F w ρ μK u := by
  exact integral_integral_jordanArchPrimitive F w ρ σ μK hu hc h

end Langlands.KazhdanPatterson.RankTwoMoments
