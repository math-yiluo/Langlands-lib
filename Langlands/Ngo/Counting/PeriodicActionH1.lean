import Langlands.Cohomology.Profinite.Dimension.Procyclic
import Langlands.Ngo.Counting.UnramifiedComparison

/-! # Locally constant cohomology of a periodic automorphism -/

namespace Langlands.Ngo.Counting

open Function GroupTheory ProfiniteCohomology
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v

/-- The given generator acts by `s`, and the orbits are continuous with
discrete coefficients. -/
def ExtendsPeriodicAction {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {P : Type v} [CommGroup P] (F : Γ) (s : P ≃* P) (a : MulDistribMulAction Γ P) : Prop :=
  (∀ x, a.smul F x = s x) ∧ ∀ x, IsLocallyConstant (fun g => a.smul g x)

/-- Evaluate a continuous cocycle at the specified generator. -/
def EvaluatesPeriodicH1 {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {P : Type v} [CommGroup P] [MulDistribMulAction Γ P] (F : Γ) (s : P ≃* P)
    (e : LocallyConstantH1 Γ P ≃* CommGroup.torsion (TwistCoinvariants s)) : Prop :=
  ∀ (z : Cocycle Γ P) (hz : IsLocallyConstant z.val),
    (e (lcClass z hz)).val = twistClass s (z.val F)

/-- A pointwise periodic automorphism defines a unique action of a compact
procyclic group with cyclic quotients of every order. Its locally constant
first cohomology is the torsion in the group of twisted classes. -/
def PeriodicActionH1Statement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (F : Γ), IsZHatGenerator F → ∀ (P : Type v) [CommGroup P] (s : P ≃* P),
    (∀ x, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n x) →
    (∃ a : MulDistribMulAction Γ P, ExtendsPeriodicAction F s a ∧
      ∀ a', ExtendsPeriodicAction F s a' → ∀ g x, a'.smul g x = a.smul g x) ∧
    ∀ [a : MulDistribMulAction Γ P], ExtendsPeriodicAction F s a →
      ∃! e, EvaluatesPeriodicH1 (P := P) F s e

end Langlands.Ngo.Counting
