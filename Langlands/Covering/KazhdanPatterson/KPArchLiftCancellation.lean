import Langlands.Covering.KazhdanPatterson.KPArchJointCancellation

/-! # Independence of the lift in the vanishing triangular integral -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open scoped Classical RestrictedProduct
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Set Function _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  {P : ArchimedeanPlaceModel K 𝕜} {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension
local notation "G" => kpPureArchimedeanSubgroup C.datum

private theorem right_eq {x y : G}
    (h : ∀ v : I, x.val.right (.inr v) = y.val.right (.inr v)) : x.val.right = y.val.right := by
  obtain ⟨x, rfl⟩ := kpArchAssembly_surjective C.datum x
  obtain ⟨y, rfl⟩ := kpArchAssembly_surjective C.datum y
  apply RestrictedProduct.ext
  rintro (v | v)
  · rfl
  · exact h v

theorem continuous_lifts_differ {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (u : X) (γ δ : X → G) (h : ∀ z, ∀ v : I, (γ z).val.right (.inr v) = (δ z).val.right (.inr v)) :
    letI := C.topology
    letI := C.datum.adelicTopology
    Continuous γ → Continuous δ → ∃ a : rootsOfUnity n K, ∀ z,
      (γ z).val = inl C.datum.cocycle a * (δ z).val := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro hγ hδ
  have hp := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have : T2Space G := hp.2.1
  let p := kpPureArchimedeanProjection C.datum
  let d (z : X) := γ z * (δ z)⁻¹
  have hd : Continuous d := hγ.mul hδ.inv
  have hm (z : X) : kpNumberFieldAdelicProjection C.datum (d z).val = 1 := by
    change kpNumberFieldAdelicProjection C.datum ((γ z).val * (δ z).val⁻¹) = _
    rw [map_mul, map_inv, kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicProjection_apply,
      right_eq (h z), mul_inv_cancel]
  have hk : MapsTo d univ (p.ker : Set G) := by
    intro z _
    change AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection C.datum (d z).val) = 1
    rw [hm, map_one]
  refine ⟨(d u).val.left, fun z => ?_⟩
  have he : d z = d u := isPreconnected_univ.constant_of_mapsTo hp.1.finite_ker.isDiscrete
    hd.continuousOn hk (mem_univ z) (mem_univ u)
  rw [← (kpNumberFieldAdelicProjection_eq_one_iff _ _).mp (hm u), ← he]
  exact (inv_mul_cancel_right (γ z).val (δ z).val).symm

variable (P C) in
/-- A continuous lift of a triangular line at the model place with constant linear
components at all other places. The diagonal entries here are the actual entries. -/
def IsLiftedTriangle (a b : 𝕜ˣ) (γ : 𝕜 → G) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  Continuous γ ∧ (∀ z, modelIso P ((γ z).val.right (.inr P.place)) = triangle a b z) ∧
    ∀ v : I, v ≠ P.place → ∀ z, (γ z).val.right (.inr v) = (γ 0).val.right (.inr v)

theorem TriangleMatching.isLiftedTriangle (D : TriangleMatching P C he) (x : ∀ v : I, (E) v)
    (a b : 𝕜ˣ) : IsLiftedTriangle P C (a ^ n) (b ^ n) (D.path x a b) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  refine ⟨(continuous_kpArchAssembly C.datum C.levels).comp
    (continuous_const.update P.place (D.cont a b)), ?_, ?_⟩
  · intro z
    rw [TriangleMatching.path, kpArchAssembly_right, update_self, D.proj]
  · intro v hv z
    simp only [TriangleMatching.path, kpArchAssembly_right, update_of_ne hv]

variable (D : TriangleMatching P C he) (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)

include D in
theorem IsLiftedTriangle.transfer {γ : 𝕜 → G} {a b : 𝕜ˣ}
    (h : IsLiftedTriangle P C (a ^ n) (b ^ n) γ)
    (f : (∀ v : I, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ) :
    ∃ (x : ∀ v : I, (E) v) (u : rootsOfUnity n K), ∀ z,
      jointTransfer T f (γ z) = (C.ε.val⁻¹ u : ℂ) * jointTransfer T f (D.path x a b z) := by
  obtain ⟨x, hx⟩ := kpArchAssembly_surjective C.datum (γ 0)
  have hδ := D.isLiftedTriangle x a b
  have heq (z : 𝕜) (v : I) : (γ z).val.right (.inr v) = (D.path x a b z).val.right (.inr v) := by
    by_cases hv : v = P.place
    · subst v
      exact (modelIso P).injective ((h.2.1 z).trans (hδ.2.1 z).symm)
    · rw [h.2.2 v hv, ← hx, TriangleMatching.path, kpArchAssembly_right,
        kpArchAssembly_right, update_of_ne hv]
  obtain ⟨u, hu⟩ := continuous_lifts_differ 0 γ _ heq h.1 hδ.1
  exact ⟨x, u, fun z => jointTransfer_coefficient T f u _ _ (hu z)⟩

private local instance ms : MeasurableSpace 𝕜 := borel _
variable (ν : Measure 𝕜) [ν.IsAddHaarMeasure]
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

theorem IsLiftedTriangle.signed_cancel (hT : T P.place = D.op) (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    {γ : 𝕜 → G} {a : 𝕜ˣ} (hγ : IsLiftedTriangle P C (a ^ n) (a ^ n) γ) :
    let U := fun z => jointTransfer T (signedJointSource P μ s) (γ z)
    Integrable U ν ∧ (∫ z, U z ∂ν) = 0 := by
  obtain ⟨x,u,hu⟩ := hγ.transfer D T (signedJointSource P μ s)
  obtain ⟨hi, hz⟩ := jointTransfer_signed_cancel P ν μ D T hT s h x a
  simp only [hu, integral_const_mul, hz, mul_zero, and_true]
  exact hi.const_mul _

end Langlands.KazhdanPatterson.KPArchRadial
