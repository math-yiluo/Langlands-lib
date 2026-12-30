import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Rank-one poles under restriction to a finite family of constituents -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Filter
open scoped Topology

universe u v w

namespace RankOne

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Meromorphic continuation on a fixed model, tested by scalar coefficients. -/
def WeakMeromorphic (A : ℂ → V →ₗ[ℂ] W) : Prop :=
  ∀ (x : V) (l : Module.Dual ℂ W), Meromorphic (fun z => l (A z x))

/-- A uniform lower bound on the orders of the scalar germs at the origin. -/
def OrderBound (A : ℂ → V →ₗ[ℂ] W) (n : WithTop ℤ) : Prop :=
  ∀ (x : V) (l : Module.Dual ℂ W), n ≤ meromorphicOrderAt (fun z => l (A z x)) 0

/-- A rank-one pole detected by a coefficient of the unnormalized family. -/
def HasPole (A : ℂ → V →ₗ[ℂ] W) : Prop :=
  ∃ (x : V) (l : Module.Dual ℂ W), meromorphicOrderAt (fun z => l (A z x)) 0 < 0

end RankOne

open RankOne

/-- The test for a pole in III.2.4 (5) and (7). It suffices to compare
coefficients on open sets of convergence, which may depend on the test. -/
def RankOneOrdersStatement : Prop :=
  ∀ {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {I : Type w} [Fintype I] {X Y : I → Type v}
    [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
    [∀ j, AddCommGroup (Y j)] [∀ j, Module ℂ (Y j)]
    (A : ℂ → V →ₗ[ℂ] W) (B : ∀ j, ℂ → X j →ₗ[ℂ] Y j),
    WeakMeromorphic A → (∀ j, WeakMeromorphic (B j)) →
    ∀ (p : ∀ j, V →ₗ[ℂ] X j) (q : ∀ j, W →ₗ[ℂ] Y j) (e : ∀ j, Y j →ₗ[ℂ] W),
      (∀ j, Function.Surjective (p j)) → (∀ y, ∑ j, e j (q j y) = y) →
      (∀ j (x : V) (l : Module.Dual ℂ (Y j)), ∃ a : ℂ, ∀ᶠ z in 𝓝 a,
        l (q j (A z x)) = l (B j z (p j x))) →
      (∀ j (x : V) (l : Module.Dual ℂ (Y j)), ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        l (q j (A z x)) = l (B j z (p j x))) ∧
      (∀ n, OrderBound A n ↔ ∀ j, OrderBound (B j) n) ∧
      (HasPole A ↔ ∃ j, HasPole (B j))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RankOneOrdersStatement
