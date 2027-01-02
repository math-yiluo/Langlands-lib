import Langlands.Representation.RealReductive.MinimalParabolicRefinement
import Langlands.Representation.RealReductive.SmoothInduction

/-! # Local compact bounds for the opposite coordinate -/

namespace Langlands.RealReductive.ParabolicPair

universe u v

/-- Near a point where the opposite nilradical and the conjugated nilradical
have zero intersection, all opposite coordinates that occur lie in one compact set. -/
def OppositeCoordinateBound : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} (P : ParabolicPair R), P.IsMinimal → ∀ g : G,
    (∀ X : A, X ∈ P.oppositePair.nilradical → R.ad g⁻¹ X ∈ P.nilradical → X = 0) →
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ ∃ K : Set (P.coverNbar (MonoidHom.id G)),
      IsCompact K ∧ ∀ (n : P.coverNbar (MonoidHom.id G)) (s : P.inducingSubgroup),
        (n : G) * (s : G) ∈ U → n ∈ K

end Langlands.RealReductive.ParabolicPair
