import Langlands.Stabilization.Global.StandardTraceInterpolation
import Langlands.Stabilization.Global.StandardFourier

/-! # Standard characters from exact flags on the ordinary test space -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe b l z

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {U : Submodule ℂ (H → ℂ)} {D : TestIdeal U} {J : Type}
  {π : J → TestAction.{z} M U}

/-- An algebraic flag in the space of `P` with quotients identified with
simple test cores. The multiplicity function counts successive quotients. -/
inductive TestFlag (P : TestAction.{l} M U) (C : ∀ j, TestCore D (π j)) :
    Submodule ℂ P.V → (J →₀ ℕ) → Prop where
  | nil : TestFlag P C ⊥ 0
  | step {W V : Submodule ℂ P.V} {m : J →₀ ℕ} (prev : TestFlag P C W m)
      (i : W ≤ V) (stable : ∀ f : U, ∀ x : V, P.act f x.val ∈ V)
      (j : J) (q : V →ₗ[ℂ] (C j).V) (onto : Function.Surjective q)
      (exactness : (Submodule.inclusion i).range = q.ker)
      (action : ∀ f : U, ∀ x : V, q ⟨P.act f x.val, stable f x⟩ = D.incl f • q x) :
      TestFlag P C V (m + Finsupp.single j 1)

/-- Compact-finite operators with range in a flagged subspace give the
standard character as the sum of the characters of its composition factors. -/
def StandardCompositionStatement : Prop :=
  ∀ {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {U : Submodule ℂ (H → ℂ)} {D : TestIdeal U} {J : Type}
    {π : J → TestAction.{z} M U} (C : ∀ j, TestCore D (π j))
    (B : InducingBlock.{b,l} M U) (r : B.Label) (V : Submodule ℂ (B.part r).V)
    (m : J →₀ ℕ), TestFlag (B.part r) C V m →
    (∀ f, FiniteDimensional ℂ ((B.part r).act f).toLinearMap.range) →
    (∀ f x, (B.part r).act f x ∈ V) →
    ∀ f, B.standard r f = ∑ j ∈ m.support, (m j : ℂ) * operatorTrace ((π j).act f)

end Langlands.Stabilization.Global
