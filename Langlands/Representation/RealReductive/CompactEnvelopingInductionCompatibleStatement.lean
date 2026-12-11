import Langlands.Representation.RealReductive.CompactEnvelopingInduction

/-! # Compatibility of compact enveloping induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair

universe u v w

/-- The diagonal compact action and the left Lie action form a Harish-Chandra module. -/
def CompactEnvelopingInductionCompatibleStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ E : ModuleRep.{v, u, w} R.compactPair,
    R.IsGKModule (CompactEnvelopingInduction.groupAction E)
      (CompactEnvelopingInduction.lieAction E)

end Langlands.RealReductive
