import Langlands.Covering.KazhdanPatterson.KPJointArchVanish

/-! # Signed triangular cancellation after averaging the positive centre -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
open scoped Classical Matrix.Norms.Operator NNReal Pointwise
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField Global Function Set
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open private integral_compact_average from Langlands.Covering.KazhdanPatterson.KPJointArchVanish
open private model_bi from Langlands.Covering.KazhdanPatterson.KPJointEqualModulus

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
    (P : ArchimedeanPlaceModel K 𝕜)
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (KTheory.placeCompletion K (.inr v))
local notation "G" => (∀ v : I, (L) v)
local notation "e" => modelIso P
local notation "M" => GeneralLinear 2 𝕜

/-- Vary the upper triangular coordinate at the selected infinite place. -/
def jointTriangle (y : G) (a b : 𝕜ˣ) (z : 𝕜) : G :=
  update y P.place ((e).symm (triangle a b z))

theorem isClosedEmbedding_jointTriangle (y : G) (a b : 𝕜ˣ) :
    Topology.IsClosedEmbedding (jointTriangle P y a b) := by
  have ht : ∀ w : I, T2Space ((L) w) := fun w => by
    have : T2Space (KTheory.placeCompletion K (.inr w)) := inferInstanceAs (T2Space w.Completion)
    infer_instance
  let c := (Real.sqrt (‖(a : 𝕜)‖ * ‖(b : 𝕜)‖) : 𝕜)
  have hc : c ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mul_pos (norm_pos_iff.mpr a.ne_zero) (norm_pos_iff.mpr b.ne_zero))).ne'
  let f := fun g : M => c⁻¹ * g.val 0 1
  have hf : Continuous f := by unfold f; fun_prop
  have hi : LeftInverse f (triangle a b) := fun z => inv_mul_cancel_left₀ hc z
  exact (isClosedEmbedding_update y P.place).comp ((e).symm.toHomeomorph.isClosedEmbedding.comp
    (hi.isClosedEmbedding hf (continuous_triangle a b)))

variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)

/-- The radius at one place controls the whole positive-centre integral. -/
theorem compact_restriction_radius {a : G → ℂ} (ha : HasCompactSupport a) (x : (L) P.place) :
    ∃ S : Set ℝ≥0ˣ, IsCompact S ∧ ∀ y : G, radius (e (y P.place)) = radius (e x) →
      kpJointSplitSource α a y = kpJointSplitSource (α.restrict S) a y := by
  have hB := ha.isCompact.image (continuous_apply P.place)
  refine ⟨_,hB.image (continuous_splitParameter P x),fun y hy => ?_⟩
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  by_contra h
  apply ht
  refine ⟨_,mem_image_of_mem _ (subset_tsupport a h),?_⟩
  change splitParameter P x (splitScalar P.place t * y P.place) = t
  have hp := splitParameter_mul_conj P (y P.place) 1 t
  rw [inv_one, one_mul, mul_one] at hp
  rw [splitParameter] at hp ⊢
  rwa [hy] at hp

private local instance : MeasurableSpace 𝕜 := borel _
private local instance : BorelSpace 𝕜 := ⟨rfl⟩
variable [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α]
    (ν : Measure 𝕜) [ν.IsAddHaarMeasure]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
local notation "A" => signedJointSource P μ s
include h

theorem signed_triangle_compact (y : G) {a b : 𝕜ˣ} (hab : ‖(a : 𝕜)‖ = ‖(b : 𝕜)‖)
    {S : Set ℝ≥0ˣ} (hS : IsCompact S) :
    let f := fun z => kpJointSplitSource (α.restrict S) A (jointTriangle P y a b z)
    Integrable f ν ∧ (∫ z, f z ∂ν) = 0 := by
  have ht : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have ha := signedJointSource_spherical P μ s
  have hp := isClosedEmbedding_jointTriangle P y a b
  have hf := ha.compactAverage α hS
  refine ⟨(hf.1.comp hp.continuous).integrable_of_hasCompactSupport
    (hf.2.1.comp_isClosedEmbedding hp), ?_⟩
  exact integral_compact_average (μ := ν) α hp.isProperMap continuous_splitTuple ha.1 ha.2.1
    (fun t => signed_equalModulus_triangle P ν μ s h t y hab) hS

theorem signed_triangle_average (y : G) {a b : 𝕜ˣ} (hab : ‖(a : 𝕜)‖ = ‖(b : 𝕜)‖) :
    let f := fun z => kpJointSplitSource α A (jointTriangle P y a b z)
    Integrable f ν ∧ (∫ z, f z ∂ν) = 0 := by
  obtain ⟨S,hS,hc⟩ := compact_restriction_radius P α (signedJointSource_spherical P μ s).2.1
    ((e).symm (triangle a b 0))
  have he (z : 𝕜) := hc (jointTriangle P y a b z) (by
    simp only [jointTriangle,update_self,ContinuousMulEquiv.apply_symm_apply,radius_triangle])
  simp only [he]
  exact signed_triangle_compact P α ν μ s h y hab hS

end Langlands.KazhdanPatterson.KPArchRadial
