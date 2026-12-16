import Langlands.Endoscopy.Nonstandard.PairedRootData

/-! # Rational scales of corresponding roots -/

noncomputable section

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- The positive scalar relating two signed roots under pullback. -/
def ScalesRoot {A B : BasedDatum} (ψ : Isogeny A B) (i : A.I) (j : B.I) (q : ℚ) : Prop :=
  0 < q ∧ ψ.pull (ratMap B.X (B.datum.root j)) = q • ratMap A.X (A.datum.root i)

/-- Clear the denominator in one direction and the numerator in the other. -/
def RootScaleBounds {A B : BasedDatum} (ψ : Isogeny A B) (i : A.I) (j : B.I) (q : ℚ) : Prop :=
  (∀ n : ℕ, (∃ x : A.X, n • ψ.pull (ratMap B.X (B.datum.root j)) = ratMap A.X x) →
    q.den ∣ 2 * n) ∧
  (∀ n : ℕ, (∃ y : B.X, n • ψ.pull.symm (ratMap A.X (A.datum.root i)) = ratMap B.X y) →
    q.num.natAbs ∣ 2 * n)

/-- A matching of all signed roots with explicit control on their scales. -/
def RootScalingStatement {A B : BasedDatum} (ψ : Isogeny A B) : Prop :=
  ∃ (σ : B.I ≃ A.I) (q : B.I → ℚ), ∀ j : B.I,
    ScalesRoot ψ (σ j) j (q j) ∧ RootScaleBounds ψ (σ j) j (q j)

end Langlands.Ngo.Nonstandard
