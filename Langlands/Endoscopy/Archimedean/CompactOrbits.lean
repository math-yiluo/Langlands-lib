import Langlands.Endoscopy.Archimedean.CompactTransfer
import Langlands.Representation.FiniteVectors

/-! # The compact types in a translate span -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open FiniteVectors CompactSplitting

universe u v p

variable {K : Type u} [Group K] [TopologicalSpace K]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The sum of the allowed types in the ambient representation. -/
def typeSum (ρ : Representation ℂ K V) (Ω : Set (KType K)) : Submodule ℂ V :=
  ⨆ τ ∈ Ω, isotypicPart τ.rep ρ

/-- In the cyclic representation itself the images of the indicated irreducibles
span the entire space. -/
def HasCyclicTypes (ρ : Representation ℂ K V) (Ω : Set (KType K)) (f : V) : Prop :=
  typeSum (orbitSubrepresentation ρ f).toRepresentation Ω = ⊤

/-- The ambient and cyclic type conditions agree. On continuous tests their
union over finite sets is exactly finiteness of the two translation spans. -/
def CompactOrbitsStatement : Prop :=
  (∀ {K : Type u} [Group K] [TopologicalSpace K]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (Ω : Set (KType K)) (f : V),
    f ∈ typeSum ρ Ω ↔ HasCyclicTypes ρ Ω f) ∧
  (∀ (A : Tests.{u,v}) (Ω : Set A.Types) (f : A.test),
    A.HasTypes Ω f ↔ HasCyclicTypes A.left Ω f.val ∧ HasCyclicTypes A.right Ω f.val) ∧
  (∀ (A : Tests.{u,v}) (f : A.test),
    (∃ Ω : Finset A.Types, A.HasTypes ↑Ω f) ↔
      IsFiniteVector A.left f.val ∧ IsFiniteVector A.right f.val) ∧
  (∀ {I : Type p} [Finite I] (A : I → Tests.{u,v}) (f : Source A),
    KFinite A f ↔ ∀ i, IsFiniteVector (A i).left (f i).val ∧
      IsFiniteVector (A i).right (f i).val)

end Langlands.Endoscopy.Archimedean.CompactTransfer
