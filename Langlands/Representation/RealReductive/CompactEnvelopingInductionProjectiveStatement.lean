import Langlands.Representation.RealReductive.CompactEnvelopingInductionUniversalStatement

/-! # Projectivity and generation by compact enveloping induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair
open CompactEnvelopingInduction

universe u v w w' w''

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A map from compact induction intertwines the group and Lie actions. -/
def CompactEnvelopingInduction.IsIntertwiner {R : RealReductiveGroup 𝔸 G}
    (E : ModuleRep.{v, u, w} R.compactPair) (X : GKModule.{u, v, w'} R)
    (f : Space E →ₗ[ℂ] X.Space) : Prop :=
  (∀ (k : R.maximalCompact) (x : Space E), f (groupAction E k x) = X.compactAction k (f x)) ∧
  ∀ (Z : R.complexLieAlgebra) (x : Space E), f (lieAction E Z x) = X.lieAction Z (f x)

/-- Compact enveloping induction gives projective modules and surjects onto every
irreducible module from a finite-dimensional compact coefficient space. -/
def CompactEnvelopingInductionProjectiveStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  (∀ (E : ModuleRep.{v, u, w} R.compactPair)
      (X : GKModule.{u, v, w'} R) (Y : GKModule.{u, v, w''} R)
      (q : X.Space →ₗ[ℂ] Y.Space) (_ : X.IsIntertwiner Y q) (_ : Function.Surjective q)
      (f : Space E →ₗ[ℂ] Y.Space) (_ : IsIntertwiner E Y f),
      ∃ g : Space E →ₗ[ℂ] X.Space, IsIntertwiner E X g ∧ q.comp g = f) ∧
    ∀ (X : GKModule.{u, v, w} R) (_ : X.IsIrreducible),
      ∃ E : ModuleRep.{v, u, w} R.compactPair, Module.Finite ℂ E.Space ∧
        ∃ p : Space E →ₗ[ℂ] X.Space, IsIntertwiner E X p ∧ Function.Surjective p

end Langlands.RealReductive
