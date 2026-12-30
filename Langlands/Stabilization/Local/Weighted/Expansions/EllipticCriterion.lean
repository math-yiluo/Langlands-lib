import Langlands.Stabilization.Local.Weighted.Expansions.RankOneOrders
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # The two ellipticity tests under restriction -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Filter RankOne
open scoped Topology

universe v w

/-- An unnormalized rank-one family on fixed source and target models. -/
structure RankOne.Wall where
  V : Type v
  W : Type v
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  [addW : AddCommGroup W]
  [modW : Module ℂ W]
  op : ℂ → V →ₗ[ℂ] W
  meromorphic : WeakMeromorphic op

attribute [instance] RankOne.Wall.addV RankOne.Wall.modV RankOne.Wall.addW RankOne.Wall.modW

/-- The action on the real quotient and the walls used to test triviality
of the reflection subgroup in III.2.4. -/
structure EllipticTest where
  space : Type v
  [add : AddCommGroup space]
  [module : Module ℝ space]
  [finite : FiniteDimensional ℝ space]
  action : space ≃ₗ[ℝ] space
  root : Type w
  [finitelyMany : Finite root]
  wall : root → Wall.{v}

attribute [instance] EllipticTest.add EllipticTest.module EllipticTest.finite
  EllipticTest.finitelyMany

namespace EllipticTest

def Passes (H : EllipticTest) : Prop :=
  (∀ x, H.action x = x → x = 0) ∧ ∀ a, ¬ HasPole (H.wall a).op

/-- The constituent coordinates for a single wall. The operator equalities
are required only on open sets of convergence. -/
structure Splitting (A : Wall.{v}) {I : Type w} [Fintype I] (B : I → Wall.{v}) where
  p : ∀ j, A.V →ₗ[ℂ] (B j).V
  q : ∀ j, A.W →ₗ[ℂ] (B j).W
  e : ∀ j, (B j).W →ₗ[ℂ] A.W
  onto : ∀ j, Function.Surjective (p j)
  total : ∀ y, ∑ j, e j (q j y) = y
  project : ∀ j x, ∃ a : ℂ, ∀ᶠ z in 𝓝 a, q j (A.op z x) = (B j).op z (p j x)
  conjugate : ∀ j k, ∃ (r : (B j).V ≃ₗ[ℂ] (B k).V) (s : (B j).W ≃ₗ[ℂ] (B k).W),
    ∀ x, ∃ a : ℂ, ∀ᶠ z in 𝓝 a, s ((B j).op z x) = (B k).op z (r x)

/-- Matching the quotient actions and all rank-one tests. -/
structure Comparison (H : EllipticTest.{v,w}) {I : Type w} [Fintype I]
    (S : I → EllipticTest.{v,w}) where
  transport : ∀ j, H.space ≃ₗ[ℝ] (S j).space
  equivariant : ∀ j x, transport j (H.action x) = (S j).action (transport j x)
  roots : ∀ j, H.root ≃ (S j).root
  split : ∀ a, Splitting (H.wall a) (fun j => (S j).wall (roots j a))

end EllipticTest

/-- Both tests descend to, and are detected by, any chosen constituent. -/
def EllipticCriterionStatement : Prop :=
  ∀ (H : EllipticTest.{v,w}) {I : Type w} [Fintype I] (S : I → EllipticTest.{v,w})
    (C : H.Comparison S) (j : I),
    (∀ a n, OrderBound (H.wall a).op n ↔ OrderBound ((S j).wall (C.roots j a)).op n) ∧
    (H.Passes ↔ (S j).Passes)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.EllipticCriterionStatement
