import Langlands.Global.HermitianUnitaryExtension

/-! # Topology of the isometry group of a Hermitian triple -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

open Langlands.Shimura Module Topology LinearMap.GeneralLinearGroup Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
local notation "V" => (D × D × D)
local notation "E" => Module.End R V

/-- An isometry as an invertible endomorphism. -/
def frameUnitaryGL : frameUnitary σ a →* Eˣ :=
  (generalLinearEquiv R V).symm.toMonoidHom.comp (frameUnitary σ a).subtype

variable [TopologicalSpace R]
private local instance : TopologicalSpace E := moduleTopology R E
private local instance : IsModuleTopology R E := ⟨rfl⟩

/-- The subspace topology from the group of units of the endomorphism ring. -/
scoped instance frameUnitaryTopology : TopologicalSpace (frameUnitary σ a) :=
  TopologicalSpace.induced (frameUnitaryGL σ a) inferInstance

theorem isEmbedding_frameUnitaryGL : IsEmbedding (frameUnitaryGL σ a) :=
  ⟨⟨rfl⟩, (generalLinearEquiv R V).symm.injective.comp Subtype.val_injective⟩

variable [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D]

private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing R E

scoped instance frameUnitaryTopologicalGroup : IsTopologicalGroup (frameUnitary σ a) :=
  isTopologicalGroup_induced (frameUnitaryGL σ a)

section Evaluation
variable [TopologicalSpace D] [IsModuleTopology R D]

omit [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D] in
private theorem continuous_gl_eval (x : V) : Continuous fun g : Eˣ => g.val x :=
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd R D
  (IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ (R := R) (M₂ := V) x)).comp Units.continuous_val

omit [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D] in
theorem continuous_frameUnitary_eval (x : V) : Continuous fun g : frameUnitary σ a => g.val x :=
  (continuous_gl_eval (R := R) x).comp (isEmbedding_frameUnitaryGL σ a).continuous

theorem continuous_frameUnitary_eval_inv (x : V) :
    Continuous fun g : frameUnitary σ a => g.val.symm x :=
  (continuous_frameUnitary_eval σ a x).comp continuous_inv

end Evaluation

private def freeCoordinates (R M : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [TopologicalSpace M] [IsModuleTopology R M] : M ≃ₜ (Free.ChooseBasisIndex R M → R) :=
  let : ContinuousAdd M := IsModuleTopology.toContinuousAdd R M
  let e := (Free.chooseBasis R M).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance [T2Space R] : T2Space E := (freeCoordinates R E).symm.t2Space

scoped instance frameUnitaryT2 [T2Space R] : T2Space (frameUnitary σ a) :=
  (isEmbedding_frameUnitaryGL σ a).t2Space

scoped instance frameUnitarySecondCountable [SecondCountableTopology R] :
    SecondCountableTopology (frameUnitary σ a) := by
  let : SecondCountableTopology E := (freeCoordinates R E).secondCountableTopology
  let : SecondCountableTopology Eᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology Eˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  exact (isEmbedding_frameUnitaryGL σ a).secondCountableTopology

theorem isClosedEmbedding_frameUnitaryGL [T2Space R] : IsClosedEmbedding (frameUnitaryGL σ a) := by
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let : T2Space D := (freeCoordinates R D).symm.t2Space
  have he : range (frameUnitaryGL σ a) =
      ⋂ x : V, ⋂ y : V, {g : Eˣ | framePair σ a (g.val x) (g.val y) = framePair σ a x y} := by
    ext g
    simp only [mem_iInter,mem_ofPred_eq]
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro hg
      exact ⟨⟨generalLinearEquiv R V g,hg⟩,(generalLinearEquiv R V).symm_apply_apply g⟩
  refine ⟨isEmbedding_frameUnitaryGL σ a, ?_⟩
  rw [he]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_eq ((IsModuleTopology.continuous_bilinear_of_finite_left
    (framePairLinear σ a)).comp ((continuous_gl_eval (R := R) x).prodMk
      (continuous_gl_eval (R := R) y))) continuous_const

scoped instance frameUnitaryLocallyCompact [T2Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace (frameUnitary σ a) := by
  let : LocallyCompactSpace E := (freeCoordinates R E).isClosedEmbedding.locallyCompactSpace
  exact (isClosedEmbedding_frameUnitaryGL σ a).locallyCompactSpace

scoped instance frameUnitaryMeasurableSpace : MeasurableSpace (frameUnitary σ a) := borel _
scoped instance frameUnitaryBorel : BorelSpace (frameUnitary σ a) := ⟨rfl⟩

end Langlands.Global.WeilSiegel
