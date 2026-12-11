import Langlands.Representation.RealReductive.CompactEnvelopingCoinvariantEndomorphism

/-! # Central finiteness of compact enveloping nilradical coinvariants -/

set_option autoImplicit false

namespace Langlands.RealReductive

open CompactEnvelopingInduction
open Langlands.Archimedean.HarishChandraPair

universe u v w

/-- For a minimal parabolic in inner type, compact enveloping induction from a
finite-dimensional coefficient module has centrally finite nilradical coinvariants. -/
def CompactEnvelopingCoinvariantCenterFiniteStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (P : ParabolicPair R) (_ : P.IsMinimal)
    (E : ModuleRep.{v, u, w} R.compactPair) [Module.Finite ℂ E.Space],
    letI := coinvariantCenterModule P E hR
    Module.Finite R.envelopingCenter (NilradicalCoinvariants P E)

end Langlands.RealReductive
