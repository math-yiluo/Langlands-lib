import Langlands.Covering.KazhdanPatterson.KPJointSplitPair

/-! # Compact averages of the positive scalar translates -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Global KTheory NumberField _root_.MeasureTheory Function Set _root_.Topology
open scoped NNReal Classical Pointwise
open private scalarSection from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "G" => (∀ v : I, (L) v)

/-- The tuple of infinite components of the positive determinant-norm section. -/
def splitTuple (K : Type) [Field K] [NumberField K] (t : ℝ≥0ˣ) :
    ∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v)) :=
  fun v => splitScalar v t

theorem continuous_splitTuple : Continuous (splitTuple K) := by
  apply continuous_pi
  intro v
  have hc := (RestrictedProduct.continuous_eval (Sum.inr v)).comp
    (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 2).symm.continuous
  have he : Continuous (kpAdelicGLEval 2 (.inr v)) :=
    hc.congr (fun g => kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 2 _ g)
  exact he.comp scalarSection.continuous

private theorem first_countable (B : Type*) [TopologicalSpace B] [SecondCountableTopology B] :
    FirstCountableTopology B := inferInstance

variable [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [IsLocallyFiniteMeasure α]

theorem IsJointSphericalTest.compactAverage {a : G → ℂ} (ha : IsJointSphericalTest a)
    {S : Set ℝ≥0ˣ} (hS : IsCompact S) : IsJointSphericalTest (kpJointSplitSource (α.restrict S) a) := by
  have ht (v : I) : T2Space ((L) v) := by
    have : T2Space (placeCompletion K (.inr v)) := inferInstanceAs (T2Space v.Completion)
    infer_instance
  have := first_countable (InfiniteAdelicGL K 2)
  have : FirstCountableTopology G :=
    (jointCoordinates K).toHomeomorph.symm.isEmbedding.firstCountableTopology
  have : LocallyCompactSpace G := (jointCoordinates K).toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have hc : Continuous (kpJointSplitSource (α.restrict S) a) := by
    have hh : Continuous (uncurry fun (x : G) (t : ℝ≥0ˣ) => KPArchRadial.splitTranslate a t x) :=
      ha.1.comp ((continuous_splitTuple.comp continuous_snd).mul continuous_fst)
    exact continuous_parametric_integral_of_continuous (μ := α) hh hS
  have hs : HasCompactSupport (kpJointSplitSource (α.restrict S) a) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((hS.image (continuous_splitTuple (K := K)).inv).mul ha.2.1.isCompact)
    intro g hg
    by_contra hn
    apply hg
    refine (integral_congr_ae ?_).trans (integral_zero ℝ≥0ˣ ℂ)
    filter_upwards [ae_restrict_mem hS.measurableSet] with t ht
    by_contra h
    exact hn ⟨_,mem_image_of_mem _ ht,_, subset_tsupport a h, inv_mul_cancel_left (splitTuple K t) g⟩
  refine ⟨hc,hs,?_⟩
  intro v b
  have hu := isClosedEmbedding_update b v
  refine ⟨hc.comp hu.continuous, hs.comp_isClosedEmbedding hu, ?_, ?_⟩
  · intro hv k l g
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      ((ha.splitTranslate t).2.2 v b).2.2.1 hv k l g)
  · intro hv k l g
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      ((ha.splitTranslate t).2.2 v b).2.2.2 hv k l g)

end Langlands.KazhdanPatterson.KPArchRadial
