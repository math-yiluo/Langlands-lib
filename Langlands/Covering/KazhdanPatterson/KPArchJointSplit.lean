import Langlands.Covering.KazhdanPatterson.KPArchSplitScalar
import Langlands.Covering.KazhdanPatterson.KPArchSignedTransfer

/-! # Translation of the joint transfer along a lifted split centre -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped Classical NNReal Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands KTheory NumberField Global Function
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  {P : ArchimedeanPlaceModel K 𝕜} {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension
local notation "G" => kpPureArchimedeanSubgroup C.datum

variable (P C he) in
theorem exists_signedTransferData_splitScalar : ∃ d : SignedTransferData P C he,
    (∀ v, MatchesCenter (d.T v)) ∧ ∀ v, MatchesSplitScalar (d.T v) := by
  have ht (v : I) : ∃ T : MatchingOperator v C he, MatchesCenter T ∧ MatchesSplitScalar T := by
    rcases v.isReal_or_isComplex with hv | hv
    · obtain ⟨⟨D,hD,h⟩⟩ := nonempty_triangleMatchingWithDilation (.ofIsReal hv) C he
      exact ⟨D.op,hD,h.splitScalar⟩
    · obtain ⟨⟨D,hD,h⟩⟩ := nonempty_triangleMatchingWithDilation (.ofIsComplex hv) C he
      exact ⟨D.op,hD,h.splitScalar⟩
  choose T hT using ht
  obtain ⟨⟨D,hD,h⟩⟩ := nonempty_triangleMatchingWithDilation P C he
  refine ⟨⟨D, update T P.place D.op, update_self ..⟩, forall_and.mp ?_⟩
  intro v
  by_cases hv : v = P.place
  · subst v; simpa only [update_self] using And.intro hD h.splitScalar
  · simpa only [update_of_ne hv] using hT v

/-- Translate every infinite coordinate by the scalar section of determinant norm `t`. -/
def splitTranslate (a : (∀ v : I, (L) v) → ℂ) (t : ℝ≥0ˣ) (g : ∀ v : I, (L) v) : ℂ :=
  a (fun v => splitScalar v t * g v)

variable {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
local notation "W" => kpArchTensor C.datum C.ε.val⁻¹ (fun v => (T v).weight)

private theorem finite_weight_ray (hT : ∀ v, MatchesSplitScalar (T v))
    (z : ℝ≥0ˣ → G) (hz : ∀ t v, (z t).val.right (.inr v) = splitScalar v t) (g : G) :
    (Set.range fun t => W (z t * g)).Finite := by
  have h := Set.Finite.pi' (fun v => (hT v).2 (g.val.right (.inr v)))
  apply (h.image (fun b : I → ℂ => ∏ v, b v)).subset
  rintro _ ⟨t,rfl⟩
  obtain ⟨x,hx⟩ := kpArchAssembly_surjective C.datum (z t * g)
  refine ⟨fun v => (T v).weight (x v), ?_, ?_⟩
  · intro v
    refine ⟨x v,t,?_,rfl⟩
    rw [← kpArchAssembly_right C.datum x v, hx, ← hz t v]
    rfl
  · change _ = W (z t * g)
    rw [← hx, kpArchTensor_assembly C.datum C.ε.val⁻¹ (fun v => (T v).weight) (fun v => (T v).anti)]

theorem jointTransfer_splitTranslate (hT : ∀ v, MatchesSplitScalar (T v))
    (z : ℝ≥0ˣ →* G) (hz : ∀ t v, (z t).val.right (.inr v) = splitScalar v t)
    (hc : letI := C.topology; letI := C.datum.adelicTopology; Continuous z)
    (a : (∀ v : I, (L) v) → ℂ) (t : ℝ≥0ˣ) (g : G) :
    jointTransfer T a (z (t ^ n) * g) = jointTransfer T (splitTranslate a t) g := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : ConnectedSpace {x : ℝ // 0 < x} :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioi (a := (0 : ℝ)))
  let : ConnectedSpace ℝ≥0ˣ := (Nonneg.unitsHomeomorphPos ℝ).connectedSpace_iff.mpr inferInstance
  have hw : Continuous (fun t => W (z t * g)) :=
    (continuous_kpArchTensor C.datum C.ε.val⁻¹ (fun v => (T v).weight) (fun v => (T v).anti)
      C.levels C.proj (fun v => (T v).continuous)).comp (hc.mul continuous_const)
  have heq : W (z (t ^ n) * g) = W (z 1 * g) :=
    isPreconnected_univ.constant_of_mapsTo (finite_weight_ray hT z hz g).isDiscrete
      hw.continuousOn (fun x _ => Set.mem_range_self x) (Set.mem_univ _) (Set.mem_univ _)
  rw [map_one, one_mul] at heq
  rw [jointTransfer, jointTransfer, heq, splitTranslate]
  congr 2
  funext v
  change (T v).point ((z (t ^ n)).val.right (.inr v) * g.val.right (.inr v)) = _
  rw [hz, (hT v).1]

end Langlands.KazhdanPatterson.KPArchRadial
