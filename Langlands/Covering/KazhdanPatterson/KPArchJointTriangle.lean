import Langlands.Covering.KazhdanPatterson.KPArchTriangleMatching
import Langlands.Covering.KazhdanPatterson.KPArchJointMatch

/-! # Triangular integration of the joint transfer -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Function _root_.MeasureTheory
attribute [local instance] trivialCoefficientAction
open private weightedEval_update from Langlands.Covering.KazhdanPatterson.KPArchJointFubini

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  {P : Global.ArchimedeanPlaceModel K 𝕜} {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension
local notation "G" => kpPureArchimedeanSubgroup C.datum

namespace TriangleMatching
variable (D : TriangleMatching P C he)

/-- Vary one lifted triangular line, with all other cover coordinates fixed. -/
def path (x : ∀ v : I, (E) v) (a b : 𝕜ˣ) (z : 𝕜) : G :=
  kpArchAssembly C.datum (update x P.place (D.lift a b z))

private local instance ms : MeasurableSpace 𝕜 := borel _
private local instance bs : BorelSpace 𝕜 := ⟨rfl⟩

variable (ν : Measure 𝕜) [ν.IsAddHaarMeasure]

theorem integrable_lift {f : (L) P.place → ℂ} (hf : IsSphericalTest P.place f) (a b : 𝕜ˣ) :
    Integrable (fun z => D.op.apply f (D.lift a b z)) ν := by
  let := C.topology (.inr P.place)
  have ht := D.op.isMatchingTest hf
  let d := (Real.sqrt (‖((a ^ n : 𝕜ˣ) : 𝕜)‖ * ‖((b ^ n : 𝕜ˣ) : 𝕜)‖) : 𝕜)
  have hd : d ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mul_pos (norm_pos_iff.mpr (a ^ n).ne_zero) (norm_pos_iff.mpr (b ^ n).ne_zero))).ne'
  let u (g : GeneralLinear 2 𝕜) := d⁻¹ * g.val 0 1
  have hu : Continuous u := by unfold u; fun_prop
  have hp : Continuous (fun y : (E) P.place => y.right) := (C.proj (.inr P.place)).continuous
  apply (ht.1.comp (D.cont a b)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (ht.2.1.isCompact.image (hu.comp ((modelIso P).continuous.comp hp)))
  intro z hz
  refine ⟨D.lift a b z, subset_tsupport _ hz, ?_⟩
  change u (modelIso P (D.lift a b z).right) = z
  rw [D.proj]
  exact inv_mul_cancel_left₀ hd z

variable (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
  (hT : T P.place = D.op) {f : (∀ v : NumberField.InfinitePlace K,
    GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}

include hT in
private theorem jointTransfer_path (x : ∀ v : I, (E) v) (a b : 𝕜ˣ) (z : 𝕜) :
    jointTransfer T f (D.path x a b z) =
      (∏ v ∈ Finset.univ.erase P.place, (T v).weight (x v)) *
        D.op.apply (fun y => f (update (fun v => (T v).point (x v).right) P.place y)) (D.lift a b z) := by
  rw [path, jointTransfer_assembly]
  exact (weightedEval_update (fun v (y : (E) v) => (T v).point y.right)
    (fun v => (T v).weight) f x P.place (D.lift a b z)).trans (by rw [← hT]; rfl)

include hT in
theorem jointTransfer_triangle (hf : IsJointSphericalTest f) (x : ∀ v : I, (E) v) (a b : 𝕜ˣ) :
    let F := fun y => f (update (fun v => (T v).point (x v).right) P.place y)
    let U := fun z => jointTransfer T f (D.path x a b z)
    let V := fun z => F ((modelIso P).symm (triangle a b z))
    Integrable U ν ∧ Integrable V ν ∧
      (∫ z, U z ∂ν) = (∏ v ∈ Finset.univ.erase P.place, (T v).weight (x v)) * ∫ z, V z ∂ν := by
  let F := fun y => f (update (fun v => (T v).point (x v).right) P.place y)
  have hF : IsSphericalTest P.place F := hf.2.2 _ _
  simp only [jointTransfer_path D T hT]
  refine ⟨(D.integrable_lift ν hF a b).const_mul _, ?_, ?_⟩
  · exact integrable_triangle ν (f := F ∘ (modelIso P).symm) (hF.1.comp (modelIso P).symm.continuous)
      (hF.2.1.comp_homeomorph (modelIso P).symm.toHomeomorph) a b
  · rw [integral_const_mul, D.integral ν F hF]

end TriangleMatching
end Langlands.KazhdanPatterson.KPArchRadial
