import Langlands.Representation.RealReductive.GKCompositionFactorSum

/-! # The class of a Harish-Chandra module from a composition series -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every factor of a full composition series is admissible, of finite length and
irreducible. The sum of the factor classes recovers the original class. -/
def GKCompositionClassStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (X : FiniteLengthHarishChandraModule.{u, v, w} R)
    (s : CompositionSeries X.val.StableLattice), s.head = ⊥ → s.last = ⊤ →
    let F := fun i : Fin s.length => X.val.subquotient (s i.castSucc) (s i.succ)
    ∃ h : ∀ i, (F i).IsAdmissible ∧ (F i).HasFiniteLength,
      (∀ i, (F i).IsIrreducible) ∧
      grothendieckGroup.ofObject R X = ∑ i, grothendieckGroup.ofObject R ⟨F i, h i⟩

end Langlands.RealReductive
