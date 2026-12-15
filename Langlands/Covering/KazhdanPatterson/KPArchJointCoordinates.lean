import Langlands.Covering.KazhdanPatterson.KPArchJointMatch
import Langlands.Global.ArchimedeanPlaceModel
import Langlands.Group.GL.FiniteProductCartan

/-! # Completion coordinates for spherical kernels at infinity -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Global.ArchimedeanGL Function _root_.Topology
variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "G" => InfiniteAdelicGL K 2
local notation "H" => standardInfiniteCompact K 2

variable (K) in
/-- Separate the infinite adelic group into the linear groups in the matching formula. -/
def jointCoordinates : G ≃ₜ* (∀ v : I, (L) v) :=
  GeneralLinear.generalLinearEquivPi (S := fun v : I => v.Completion) 2
    (RingEquiv.refl _) continuous_id continuous_id

theorem jointCoordinates_apply (g : G) (v : I) (i j : Fin 2) :
    jointCoordinates K g v i j = g i j v := rfl

section Place
variable {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel K 𝕜)
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "M" => GeneralLinear 2 𝕜

private def localUnit (k : U) : G := AdelicGL.infinite K 2 (P.inclusion 2 (Unitary.toUnits k))

private theorem localUnit_mem (k : U) : localUnit P k ∈ H :=
  ((PrimitiveAdelicHeight.mem_standardCompact_iff K 2 _).mp
    (P.inclusion_mem_standardCompact (g := Unitary.toUnits k) k.property)).1

private theorem jointCoordinates_compact (k : U) (v : I) :
    jointCoordinates K (localUnit P k) v =
      ArchimedeanPlaceModel.completionComponent v (P.inclusion 2 (Unitary.toUnits k)) := by
  rfl

private theorem jointCoordinates_compact_ne (k : U) {v : I} (hv : v ≠ P.place) :
    jointCoordinates K (localUnit P k) v = 1 := by
  rw [jointCoordinates_compact, P.completionComponent_inclusion_of_ne _ hv]

variable (e : GeneralLinear 2 (placeCompletion K (.inr P.place)) ≃ₜ* GeneralLinear 2 𝕜)
  (he : ∀ y, e y = Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom y)

include he in
private theorem jointCoordinates_compact_self (k : U) :
    e (jointCoordinates K (localUnit P k) P.place) = Unitary.toUnits k := by
  rw [jointCoordinates_compact, he]
  exact P.component_inclusion _

include he in
private theorem jointCoordinates_update (k l : U) (a : ∀ v : I, (L) v) (g : M) :
    (jointCoordinates K).symm (update a P.place (e.symm (Unitary.toUnits k * g * Unitary.toUnits l))) =
      localUnit P k * (jointCoordinates K).symm (update a P.place (e.symm g)) * localUnit P l := by
  apply (jointCoordinates K).injective
  rw [map_mul (jointCoordinates K), map_mul (jointCoordinates K), ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  funext v
  simp only [Pi.mul_apply]
  by_cases h : v = P.place
  · subst v
    apply e.injective
    rw [update_self, update_self, map_mul e, map_mul e, jointCoordinates_compact_self P e he,
      jointCoordinates_compact_self P e he, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
  · rw [update_of_ne h, update_of_ne h, jointCoordinates_compact_ne P k h,
      jointCoordinates_compact_ne P l h, one_mul, mul_one]

end Place

theorem isJointSphericalTest_of_invariant {f : G → ℂ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hi : ∀ k l : H, ∀ g, f (k.val * g * l.val) = f g) :
    IsJointSphericalTest (f ∘ (jointCoordinates K).symm) := by
  have ht (v : I) : T1Space ((L) v) := by
    have : T2Space (placeCompletion K (.inr v)) := inferInstanceAs (T2Space v.Completion)
    infer_instance
  have hc' := hc.comp (jointCoordinates K).symm.continuous
  have hs' := hs.comp_homeomorph (jointCoordinates K).symm.toHomeomorph
  refine ⟨hc', hs', ?_⟩
  intro v a
  have hu := isClosedEmbedding_update a v
  refine ⟨hc'.comp hu.continuous, hs'.comp_isClosedEmbedding hu, ?_, ?_⟩
  · intro hv k l g
    refine (congrArg f (jointCoordinates_update (.ofIsReal hv) (realLinearIso hv) (fun _ => rfl) k l a g)).trans ?_
    exact hi ⟨_,localUnit_mem (.ofIsReal hv) k⟩ ⟨_,localUnit_mem (.ofIsReal hv) l⟩ _
  · intro hv k l g
    refine (congrArg f (jointCoordinates_update (.ofIsComplex hv) (complexLinearIso hv) (fun _ => rfl) k l a g)).trans ?_
    exact hi ⟨_,localUnit_mem (.ofIsComplex hv) k⟩ ⟨_,localUnit_mem (.ofIsComplex hv) l⟩ _

end Langlands.KazhdanPatterson.KPArchRadial
