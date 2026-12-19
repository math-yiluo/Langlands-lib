import Langlands.Global.HermitianPlaneStabilizer
import Langlands.Global.HermitianUnitaryTopology

/-! # Topology on isometries of pairings on finite free modules -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Module Topology LinearMap.GeneralLinearGroup Set
namespace Langlands.Global.WeilSiegel

variable (R : Type) {X D : Type} [CommRing R] [AddCommGroup X] [Module R X]
    (P : X → X → D)
local notation "E" => Module.End R X
local notation "U" => pairingIsometries R P

/-- Realize the isometry group inside the units of the endomorphism ring. -/
def pairingIsometryGL : U →* Eˣ :=
  (generalLinearEquiv R X).symm.toMonoidHom.comp (pairingIsometries R P).subtype

variable [TopologicalSpace R]
private local instance : TopologicalSpace E := moduleTopology R E
private local instance : IsModuleTopology R E := ⟨rfl⟩

/-- Subspace topology from invertible endomorphisms with the units topology. -/
scoped instance pairingIsometryTopology : TopologicalSpace U :=
  TopologicalSpace.induced (pairingIsometryGL R P) inferInstance

theorem isEmbedding_pairingIsometryGL : IsEmbedding (pairingIsometryGL R P) :=
  ⟨⟨rfl⟩, (generalLinearEquiv R X).symm.injective.comp Subtype.val_injective⟩

variable [IsTopologicalRing R] [Module.Finite R X] [Module.Free R X]
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing R E

scoped instance pairingIsometryTopologicalGroup : IsTopologicalGroup U :=
  isTopologicalGroup_induced (pairingIsometryGL R P)

section Evaluation
variable [TopologicalSpace X] [IsModuleTopology R X] {Y : Type} [TopologicalSpace Y]

omit [IsTopologicalRing R] [Module.Finite R X] [Module.Free R X] in
private theorem continuous_pairingGL_eval (x : X) : Continuous fun g : Eˣ => g.val x :=
  let : ContinuousAdd X := IsModuleTopology.toContinuousAdd R X
  (IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ (R := R) (M₂ := X) x)).comp
    Units.continuous_val

omit [IsTopologicalRing R] [Module.Finite R X] [Module.Free R X] in
theorem continuous_pairingIsometry_eval (x : X) : Continuous fun g : U => g.val x :=
  (continuous_pairingGL_eval R x).comp (isEmbedding_pairingIsometryGL R P).continuous

private theorem continuous_end_of_pointwise (f : Y → E) (h : ∀ x, Continuous fun y => f y x) :
    Continuous f := by
  let : ContinuousAdd X := IsModuleTopology.toContinuousAdd R X
  let b := Free.chooseBasis R X
  let e := b.constr (M' := X) R
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hf : (fun y => e (fun i => f y (b i))) = f := by
    funext y
    apply b.ext
    intro i
    exact b.constr_basis R _ i
  rw [← hf]
  exact he.comp (continuous_pi fun i => h (b i))

/-- Continuity of all evaluations suffices for a homomorphism into an isometry group. -/
theorem continuous_pairingIsometry_hom [Group Y] [IsTopologicalGroup Y] (f : Y →* U)
    (he : ∀ x, Continuous fun y => (f y).val x) : Continuous f := by
  apply (isEmbedding_pairingIsometryGL R P).continuous_iff.mpr
  apply Units.continuous_iff.mpr
  refine ⟨continuous_end_of_pointwise R _ he, continuous_end_of_pointwise R _ ?_⟩
  intro x
  have h : Continuous fun y : Y => (f y⁻¹).val x := (he x).comp continuous_inv
  simp only [map_inv] at h
  exact h

variable [TopologicalSpace D] [T2Space D]

omit [IsTopologicalRing R] [Module.Finite R X] [Module.Free R X] in
theorem isClosedEmbedding_pairingIsometryGL (hp : Continuous (Function.uncurry P)) :
    IsClosedEmbedding (pairingIsometryGL R P) := by
  have hr : range (pairingIsometryGL R P) =
      ⋂ x : X, ⋂ y : X, {g : Eˣ | P (g.val x) (g.val y) = P x y} := by
    ext g
    simp only [mem_iInter,mem_ofPred_eq]
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro hg
      exact ⟨⟨generalLinearEquiv R X g,hg⟩,(generalLinearEquiv R X).symm_apply_apply g⟩
  refine ⟨isEmbedding_pairingIsometryGL R P,?_⟩
  rw [hr]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_eq (hp.comp ((continuous_pairingGL_eval R x).prodMk
    (continuous_pairingGL_eval R y))) continuous_const
end Evaluation

private def moduleCoordinates (M : Type) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [TopologicalSpace M] [IsModuleTopology R M] :
    M ≃ₜ (Free.ChooseBasisIndex R M → R) :=
  let : ContinuousAdd M := IsModuleTopology.toContinuousAdd R M
  let e := (Free.chooseBasis R M).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance [T2Space R] : T2Space E := (moduleCoordinates R E).symm.t2Space

scoped instance pairingIsometryT2 [T2Space R] : T2Space U :=
  (isEmbedding_pairingIsometryGL R P).t2Space

scoped instance pairingIsometrySecondCountable [SecondCountableTopology R] :
    SecondCountableTopology U := by
  let : SecondCountableTopology E := (moduleCoordinates R E).secondCountableTopology
  let : SecondCountableTopology Eᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology Eˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  exact (isEmbedding_pairingIsometryGL R P).secondCountableTopology

theorem pairingIsometry_locallyCompactSpace [T2Space R] [LocallyCompactSpace R]
    [TopologicalSpace X] [IsModuleTopology R X] [TopologicalSpace D] [T2Space D]
    (hp : Continuous (Function.uncurry P)) : LocallyCompactSpace U := by
  let : LocallyCompactSpace E := (moduleCoordinates R E).isClosedEmbedding.locallyCompactSpace
  exact (isClosedEmbedding_pairingIsometryGL R P hp).locallyCompactSpace

scoped instance pairingIsometryMeasurableSpace : MeasurableSpace U := borel _
scoped instance pairingIsometryBorel : BorelSpace U := ⟨rfl⟩

end Langlands.Global.WeilSiegel
