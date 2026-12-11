import Langlands.Representation.RealReductive.CompactEnvelopingNilradicalCoordinates

/-! # Detection by translated nilradical projections -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair
open CompactEnvelopingInduction

universe u v w

/-- In compact enveloping induction, the nilradical projections after all maximal
compact translates have joint kernel zero. -/
def CompactEnvelopingNilradicalDetectionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R) (hP : P.IsMinimal)
    (E : ModuleRep.{v, u, w} R.compactPair) (x : Space E),
    (∀ k : R.maximalCompact, nilradicalProjection P hP E (groupAction E k x) = 0) → x = 0

end Langlands.RealReductive
