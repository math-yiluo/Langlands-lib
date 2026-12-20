import Langlands.Weil.Representation.Semisimplification
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity

/-! # Continuous semisimplifications and trace comparison on conjugacy classes -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Ngo.Counting

open GaloisRepresentation.QuadraticFrobeniusPatching

universe u v w

variable {L : Type u} [Field L] [TopologicalSpace L] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (A B C : FiniteRepresentation.{u,v,w} L Γ)

/-- Continuity for the module topology on the endomorphism space. -/
def ContinuousAction : Prop :=
  @Continuous Γ (Module.End L A) _ (moduleTopology L (Module.End L A)) A.representation

/-- A continuous semisimple realization with the same characteristic polynomials. -/
def SemisimpleModel : Prop :=
  ContinuousAction B ∧ Representation.IsSemisimpleRepresentation B.representation ∧
    ∀ g, (B.representation g).charpoly = (A.representation g).charpoly

theorem exists_semisimpleModel (ha : ContinuousAction A) :
    ∃ D : FiniteRepresentation.{u,v,w} L Γ, SemisimpleModel A D := by
  obtain ⟨D, hd, hs, _, he, _⟩ := FiniteRepresentation.exists_semisimplification A ha
  exact ⟨D, hd, hs, he⟩

omit [TopologicalSpace L] [TopologicalSpace Γ] in
private theorem character_formula (g : Γ) :
    A.representation.character g = -(A.representation g).charpoly.nextCoeff := by
  let b := Module.finBasis L A
  rw [Representation.character, LinearMap.trace_eq_matrix_trace L b,
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]

theorem SemisimpleModel.character_eq (h : SemisimpleModel A B) :
    B.representation.character = A.representation.character := by
  funext g
  rw [character_formula, character_formula, h.2.2 g]

variable [CharZero L]

theorem SemisimpleModel.unique (hB : SemisimpleModel A B) (hC : SemisimpleModel A C) :
    Nonempty (FiniteRepresentation.Equiv B C) :=
  equiv_of_character_eq hB.2.1 hC.2.1
    ((hB.character_eq A B).trans (hC.character_eq A C).symm)

variable [IsTopologicalRing L] [T2Space L]

omit [CharZero L] [T2Space L] in
theorem ContinuousAction.continuous_character (hA : ContinuousAction A) :
    Continuous A.representation.character := by
  let : TopologicalSpace (Module.End L A) := moduleTopology L (Module.End L A)
  exact (IsModuleTopology.continuous_of_linearMap (LinearMap.trace L A)).comp hA

/-- A collection of representatives suffices if the union of their conjugacy
classes is dense. The original representations need not be semisimple. -/
theorem common_semisimpleModel_iff {ι : Type*} (f : ι → Γ)
    (hd : Dense {g : Γ | ∃ i t, g = t * f i * t⁻¹})
    (ha : ContinuousAction A) (hb : ContinuousAction B) :
    (∃ D : FiniteRepresentation.{u,v,w} L Γ, SemisimpleModel A D ∧ SemisimpleModel B D) ↔
      ∀ i, A.representation.character (f i) = B.representation.character (f i) := by
  constructor
  · rintro ⟨D, h, h'⟩ i
    exact congrFun ((h.character_eq A D).symm.trans (h'.character_eq B D)) (f i)
  · intro h
    have hc : A.representation.character = B.representation.character := by
      apply (ha.continuous_character A).ext_on hd (hb.continuous_character B)
      rintro _ ⟨i, t, rfl⟩
      rw [Representation.char_conj, Representation.char_conj, h i]
    obtain ⟨D, hD⟩ := exists_semisimpleModel A ha
    obtain ⟨E, hE⟩ := exists_semisimpleModel B hb
    obtain ⟨e⟩ := equiv_of_character_eq hD.2.1 hE.2.1
      ((hD.character_eq A D).trans (hc.trans (hE.character_eq B E).symm))
    refine ⟨D, hD, hD.1, hD.2.1, fun g => ?_⟩
    rw [← hE.2.2 g, ← Representation.Equiv.conj_apply_self g e, LinearEquiv.charpoly_conj]

end Langlands.Ngo.Counting
