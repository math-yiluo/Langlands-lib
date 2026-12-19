import Langlands.Representation.Archimedean.CoverLieGroup
import Langlands.Representation.Archimedean.HarishChandraClass
import Langlands.Representation.RealReductive.InnerType

/-! # The Harish-Chandra class condition for finite central covers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Langlands.Archimedean Langlands.RealReductive Langlands.LinearLieGroup
open scoped Manifold ContDiff
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Finite central covers of linear real reductive groups of inner type
are in the Harish-Chandra class for the lifted exponential charts. -/
def KPCoverHarishChandraStatement : Prop :=
  ∀ {A : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G), R.IsInnerType →
  ∀ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hp : IsFiniteCentralCover p),
    letI := R.coverChartedSpace p hp
    letI := R.lieGroup_cover p hp ∞
    IsHarishChandraClass (G := E) 𝓘(ℝ, R.lieAlgebra)

end Langlands.KazhdanPatterson
