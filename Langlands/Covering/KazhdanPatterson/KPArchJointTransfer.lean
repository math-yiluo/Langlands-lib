import Langlands.Covering.KazhdanPatterson.KPArchMatchingOperator
import Langlands.Covering.KazhdanPatterson.KPArchCoverTensor

/-! # Transfer of joint archimedean tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical RestrictedProduct
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField HarmonicAnalysis.Distribution _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl range_inl_eq_ker_projection)
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension
local notation "G" => kpPureArchimedeanSubgroup C.datum
variable (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
  (f : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)

/-- Apply the local weights together and evaluate the original function once on the
whole tuple of substituted matrices. -/
def jointTransfer (g : G) : ℂ :=
  kpArchTensor C.datum C.ε.val⁻¹ (fun v => (T v).weight) g *
    f (fun v => (T v).point (g.val.right (.inr v)))

theorem jointTransfer_assembly (x : ∀ v : I, (E) v) :
    jointTransfer T f (kpArchAssembly C.datum x) =
      (∏ v, (T v).weight (x v)) * f (fun v => (T v).point (x v).right) := by
  rw [jointTransfer, kpArchTensor_assembly C.datum C.ε.val⁻¹ (fun v => (T v).weight) (fun v => (T v).anti)]
  rfl

theorem jointTransfer_coefficient (a : rootsOfUnity n K) (g h : G)
    (ha : h.val = inl C.datum.cocycle a * g.val) :
    jointTransfer T f h = (C.ε.val⁻¹ a : ℂ) * jointTransfer T f g := by
  rw [jointTransfer, jointTransfer, kpArchTensor_coefficient _ _ _ a g h ha, mul_assoc]
  simp [ha]

theorem proper_jointPoint :
    letI := C.topology
    IsProperMap (fun (x : ∀ v : I, (E) v) v => (T v).point (x v).right) := by
  let := C.topology
  have := C.group
  apply IsProperMap.pi_map (f := fun v => (T v).point ∘ projection (C.datum.localCocycle (.inr v)))
  intro v
  apply (T v).proper.comp
  have hp := C.proj (.inr v)
  apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap
    (NormalizedTwoCocycle.Extension.projection_surjective _)
  rw [← range_inl_eq_ker_projection]
  exact Set.finite_range _

variable {f}
theorem continuous_jointTransfer (hf : Continuous f) :
    letI := C.topology
    letI := C.datum.adelicTopology
    Continuous (jointTransfer T f) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  apply (isOpenQuotientMap_kpArchAssembly C.datum C.levels C.proj).isQuotientMap.continuous_iff.mpr
  simp only [Function.comp_def, jointTransfer_assembly]
  exact (continuous_finsetProd _ fun v _ => (T v).continuous.comp (continuous_apply v)).mul
    (hf.comp (proper_jointPoint T).continuous)

theorem hasCompactSupport_jointTransfer (hf : HasCompactSupport f) :
    letI := C.topology
    letI := C.datum.adelicTopology
    HasCompactSupport (jointTransfer T f) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have : T2Space G := (kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj).2.1
  apply HasCompactSupport.intro (((proper_jointPoint T).isCompact_preimage hf.isCompact).image
    (continuous_kpArchAssembly C.datum C.levels))
  intro g hg
  obtain ⟨x,rfl⟩ := kpArchAssembly_surjective C.datum g
  rw [jointTransfer_assembly]
  apply mul_eq_zero_of_right
  by_contra hn
  exact hg ⟨x, subset_tsupport f hn, rfl⟩

theorem integrable_jointTransfer (hc : Continuous f) (hs : HasCompactSupport f) :
    letI := C.topology
    letI := C.datum.adelicTopology
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
      Integrable (jointTransfer T f) μ := by
  let := C.topology
  let := C.datum.adelicTopology
  intro _ _ μ _
  exact (continuous_jointTransfer T hc).integrable_of_hasCompactSupport (hasCompactSupport_jointTransfer T hs)

end Langlands.KazhdanPatterson.KPArchRadial
