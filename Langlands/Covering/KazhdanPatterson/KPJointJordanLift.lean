import Langlands.Covering.KazhdanPatterson.KPJointJordanTriangle
import Langlands.Covering.KazhdanPatterson.KPArchSmoothMatching

/-! # Signed positive-centre averages on conjugated triangular lifts -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open scoped Classical Matrix.Norms.Operator NNReal
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory Global Function JacquetLanglands TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open private weightedEval_update from Langlands.Covering.KazhdanPatterson.KPArchJointFubini
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  {P : ArchimedeanPlaceModel K 𝕜} {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension
local notation "G" => kpPureArchimedeanSubgroup C.datum
local notation "Y" => (∀ v : I, GeneralLinear 2 (placeCompletion K (.inr v)))
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "w" => P.place
local notation "e" => modelIso P

variable (P C) in
/-- A pure archimedean lift of a unitary conjugate of a repeated-diagonal triangle. -/
def IsJordanLift (a : 𝕜ˣ) (u : U) (γ : 𝕜 → G) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  Continuous γ ∧ (∀ z, e ((γ z).val.right (.inr w)) =
    (Unitary.toUnits u)⁻¹ * triangle a a z * Unitary.toUnits u) ∧
    ∀ v : I, v ≠ w → ∀ z, (γ z).val.right (.inr v) = (γ 0).val.right (.inr v)

variable (d : SignedTransferData P C he)

private theorem transfer_update (f : Y → ℂ) (x : ∀ v : I, (E) v) (b : (E) w) :
    jointTransfer d.T f (kpArchAssembly C.datum (update x w b)) =
      (∏ v ∈ Finset.univ.erase w, (d.T v).weight (x v)) *
        d.D.op.apply (fun y => f (update (fun v => (d.T v).point (x v).right) w y)) b := by
  rw [jointTransfer_assembly]
  exact (weightedEval_update (fun v (y : (E) v) => (d.T v).point y.right)
    (fun v => (d.T v).weight) f x w b).trans (by rw [← d.compat]; rfl)

theorem IsJordanLift.transfer (hu : d.D.HasUnitaryTriangles) {a : 𝕜ˣ} {u : U} {γ : 𝕜 → G}
    (h : IsJordanLift P C (a ^ n) u γ) :
    ∃ (x : ∀ v : I, (E) v) (r : rootsOfUnity n K), ∀ (f : Y → ℂ) z,
      jointTransfer d.T f (γ z) = (C.ε.val⁻¹ r : ℂ) * jointTransfer d.T f (d.D.path x a a z) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  obtain ⟨x,hx⟩ := kpArchAssembly_surjective C.datum (γ 0)
  obtain ⟨b,hb,hp,heq⟩ := hu a a u
  let δ := fun z => kpArchAssembly C.datum (update x w (b z))
  have hd : Continuous δ := (continuous_kpArchAssembly C.datum C.levels).comp
    (continuous_const.update w hb)
  have hr (z : 𝕜) (v : I) : (γ z).val.right (.inr v) = (δ z).val.right (.inr v) := by
    unfold δ
    rw [kpArchAssembly_right]
    by_cases hv : v = w
    · subst v
      rw [update_self]
      exact (e).injective ((h.2.1 z).trans (hp z).symm)
    · rw [update_of_ne hv, h.2.2 v hv, ← hx, kpArchAssembly_right]
  obtain ⟨r,hr⟩ := continuous_lifts_differ 0 γ δ hr h.1 hd
  refine ⟨x,r,fun f z => (jointTransfer_coefficient d.T f r (δ z) _ (hr z)).trans ?_⟩
  unfold δ TriangleMatching.path
  rw [transfer_update,transfer_update,heq]

private theorem point_radius (hr : HasRadialModel (d.T w)) (a : 𝕜ˣ) (z : 𝕜) :
    radius (e ((d.T w).point (d.D.lift a a z).right)) =
      radius (e ((d.T w).point (d.D.lift a a 0).right)) := by
  have h : RadialModel P (d.T w) := by
    cases P with
    | ofIsReal hv => exact hr.1 hv
    | ofIsComplex hv => exact hr.2 hv
  apply Real.log_injOn_pos (radius_pos _) (radius_pos _)
  simp only [h.1, ContinuousMulEquiv.apply_symm_apply,d.D.proj,log_radius_radialRep,radius_triangle]

private local instance : MeasurableSpace 𝕜 := borel _
private local instance : BorelSpace 𝕜 := ⟨rfl⟩
variable [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [IsLocallyFiniteMeasure α]
    (ν : Measure 𝕜) [ν.IsAddHaarMeasure]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
local notation "A" => signedJointSource P μ s
include h

theorem signed_triangle_path (hr : HasRadialModel (d.T w)) (x : ∀ v : I, (E) v) (a : 𝕜ˣ) :
    let F := fun z => jointTransfer d.T (kpJointSplitSource α A) (d.D.path x a a z)
    Integrable F ν ∧ (∫ z, F z ∂ν) = 0 := by
  have ha := signedJointSource_spherical P μ s
  let y := fun v : I => (d.T v).point (x v).right
  obtain ⟨S,hS,hc⟩ := compact_restriction_radius P α ha.2.1 ((d.T w).point (d.D.lift a a 0).right)
  have heq (z : 𝕜) : jointTransfer d.T (kpJointSplitSource α A) (d.D.path x a a z) =
      jointTransfer d.T (kpJointSplitSource (α.restrict S) A) (d.D.path x a a z) := by
    rw [TriangleMatching.path,jointTransfer_assembly,jointTransfer_assembly]
    refine congrArg (_ * ·) (hc _ ?_)
    rw [update_self]
    exact point_radius d hr a z
  obtain ⟨hi,_,hz⟩ := d.D.jointTransfer_triangle ν d.T d.compat (ha.compactAverage α hS) x a a
  have hv := (signed_triangle_compact P α ν μ s h y (a := a) (b := a) rfl hS).2
  simp only [heq]
  refine ⟨hi,hz.trans ?_⟩
  exact (congrArg (_ * ·) hv).trans (mul_zero _)

theorem IsJordanLift.signed_cancel (hr : HasRadialModel (d.T w)) (hu : d.D.HasUnitaryTriangles)
    {a : 𝕜ˣ} {u : U} {γ : 𝕜 → G} (hγ : IsJordanLift P C (a ^ n) u γ) :
    let F := fun z => jointTransfer d.T (kpJointSplitSource α A) (γ z)
    Integrable F ν ∧ (∫ z, F z ∂ν) = 0 := by
  obtain ⟨x,r,hx⟩ := hγ.transfer d hu
  obtain ⟨hi,hz⟩ := signed_triangle_path d α ν μ s h hr x a
  simp only [hx, integral_const_mul,hz,mul_zero,and_true]
  exact hi.const_mul _

end Langlands.KazhdanPatterson.KPArchRadial
