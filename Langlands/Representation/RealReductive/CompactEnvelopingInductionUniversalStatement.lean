import Langlands.Representation.RealReductive.CompactEnvelopingInduction
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Universal property of enveloping induction from a compact pair -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair

universe u v w w'

/-- Every map intertwining the compact pair actions extends uniquely to the induced space. -/
def CompactEnvelopingInductionUniversalStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (E : ModuleRep.{v, u, w} R.compactPair) (X : GKModule.{u, v, w'} R)
    (t : E.Space →ₗ[ℂ] X.Space)
    (_ : ∀ (k : R.maximalCompact) (e : E.Space),
      t (E.groupAction k e) = X.compactAction k (t e))
    (_ : ∀ (Z : R.kAlgebra) (e : E.Space),
      t (E.lieAction Z e) = X.lieAction (Z : R.complexLieAlgebra) (t e)),
    ∃! f : CompactEnvelopingInduction.Space E →ₗ[ℂ] X.Space,
      (∀ (k : R.maximalCompact) (x : CompactEnvelopingInduction.Space E),
        f (CompactEnvelopingInduction.groupAction E k x) = X.compactAction k (f x)) ∧
      (∀ (Z : R.complexLieAlgebra) (x : CompactEnvelopingInduction.Space E),
        f (CompactEnvelopingInduction.lieAction E Z x) = X.lieAction Z (f x)) ∧
      ∀ e : E.Space, f (CompactEnvelopingInduction.tensor E 1 e) = t e

end Langlands.RealReductive
