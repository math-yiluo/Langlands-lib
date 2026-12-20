import Langlands.Endoscopy.Weighted.FiniteExceptions
import Langlands.LocalField.Normalization.Definitions
import Mathlib.Data.Nat.Totient

/-! # Numerical exclusions in global stabilization -/

noncomputable section
namespace Langlands.Stabilization.Conventions

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Endoscopy.Weighted

universe u

/-- Waldspurger's maximum at absolute rank `r`, extended by zero at rank zero. -/
def waldspurgerPsi (r : ℕ) : ℕ :=
  sSup {m : ℕ | 0 < m ∧ m.totient ≤ r}

/-- The group bound for absolute rank `r` and dimension `d`. -/
def waldspurgerN (r d : ℕ) : ℕ := max (waldspurgerPsi r) d

/-- The additional local hypothesis in I.6.1, using the ramification index. -/
def mwLocalHyp {k : Type u} [Field k] [NumberField k] (r d : ℕ) (v : FinitePlace k) : Prop :=
  waldspurgerN r d * (topologicalData v).ramificationIndex + 1 < residuePrime v

/-- The two strict inequalities in VI.1.1 and VII.2.1. -/
def mwLargePrime {k : Type u} [Field k] [NumberField k] (r d : ℕ) (v : FinitePlace k) : Prop :=
  5 < residuePrime v ∧ waldspurgerN r d * completionDegree v + 1 < residuePrime v

/-- The finite-place exceptions forced by the numerical clauses of VI.1.1
and the prescribed values of the system in VI.1.10(3). -/
def mwNumericalExceptions (k : Type u) [Field k] [NumberField k]
    (r d : ℕ) (B : Finset ℚ) : Set (FinitePlace k) :=
  {v | ¬ mwLargePrime r d v ∨ ∃ b ∈ B, ¬ IsScaleUnit v b}

/-- Exact comparison of the local and global bounds, with the least enlargement
of any prescribed finite set of places for the numerical conditions. -/
def PrimeBoundsStatement : Prop :=
  (waldspurgerPsi 0 = 0 ∧ ∀ r : ℕ, 0 < r →
    IsGreatest {m : ℕ | 0 < m ∧ m.totient ≤ r} (waldspurgerPsi r)) ∧
  ∀ (k : Type u) [Field k] [NumberField k] (r d : ℕ),
    (∀ v : FinitePlace k,
      (mwLargePrime r d v ↔ 5 < residuePrime v ∧ d * completionDegree v + 1 < residuePrime v ∧
        ∀ m : ℕ, 0 < m → m.totient ≤ r → m * completionDegree v + 1 < residuePrime v) ∧
      (mwLargePrime r d v → mwLocalHyp r d v) ∧
      ((mwLocalHyp r d v ∧ ¬ mwLargePrime r d v) ↔
        waldspurgerN r d * (topologicalData v).ramificationIndex + 1 < residuePrime v ∧
        residuePrime v ≤ max 5 (waldspurgerN r d * (topologicalData v).ramificationIndex *
          (topologicalData v).residueDegree + 1))) ∧
    ∀ (S : Finset (FinitePlace k)) (B : Finset ℚ), 0 ∉ B →
      IsLeast {V : Set (FinitePlace k) | V.Finite ∧ (S : Set (FinitePlace k)) ⊆ V ∧
        ∀ v ∉ V, mwLargePrime r d v ∧ ∀ b ∈ B, IsScaleUnit v b}
        ((S : Set (FinitePlace k)) ∪ mwNumericalExceptions k r d B)

end Langlands.Stabilization.Conventions
