import Langlands.Stabilization.Descent.DescentRankSubstitution

/-! # The weak dimension bound and substitution through the ambient dimension -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients Endoscopy.Nonstandard
open Nonstandard Nonstandard.Bound DescentRank DescentStrict

universe u

/-- The component data for the weak inequality in III.6.1. A positive-cost
component needs a reduction even when its cost exhausts the budget. -/
def DescentRank.Weak {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) (n : ℕ) : Prop :=
  ∀ i : Vertex B, ∃ k : Kind, Profile (scales T i) k ∧
    (k.cost = 0 ∨ ∃ R : Reduction i, Fits k R.host R.copies ∧ R.total ≤ n)

/-- The numerical bound for all diagrams, and the VI.5.8 application to
finite families outside the quasi-split inner and particular cases. -/
def DescentWeakStatement : Prop :=
  DescentRankStatement → NonstandardBoundStatement → DescentStrictStatement →
  (∀ {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) {n : ℕ},
    Weak T n → inductionBound T ≤ n) ∧
  (NonstandardSubstitutionStatement.{u} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (X : Triplet F),
      ¬ X.QuasiSplitInner → ¬ X.Particular →
      limit X = X.dimSC + 1 ∧
      ∀ (M : Presentations.{u}) (J : Type) [Fintype J] (r : J → M.Row V) (c : J → ℂ),
        M.Below (limit X) → (∀ j, Weak (r j).T X.dimSC) →
        (∀ j, inductionBound (r j).T < limit X) ∧
        (∀ j, (r j).second = (r j).first) ∧
        ∑ j, c j * (r j).second = ∑ j, c j * (r j).first)

end Langlands.Stabilization.Descent
