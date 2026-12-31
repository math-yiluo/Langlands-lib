import Langlands.Stabilization.Descent.NonstandardProfiles

/-! # Restricting the nonstandard induction integer to smaller diagrams -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard
open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- Each component of the smaller triple embeds with proportional scales
in a component of the larger triple. Degree control is needed only on
components with nonconstant scales. -/
def Bound.Restriction {F : Type} [Field F] {A B C D : Pinned F}
    (T : Triple A B) (U : Triple C D) (proper : Prop) : Prop :=
  ∀ i : Vertex B, ∃ (j : Vertex D) (e : ↥(component i) ↪ ↥(component j)) (q : ℚ),
    0 < q ∧ (∀ x, scales U j (e x) = q * scales T i x) ∧
    (¬Profile (scales T i) .identity → degree i ≤ degree j ∧ (proper → ¬Function.Surjective e))

/-- Numerical part of the strict induction on the simply connected
covers of proper Levi subgroups in VII.9.5. -/
def NonstandardSubdiagramStatement : Prop :=
  (∀ {ι κ : Type} [Finite ι] [Finite κ] (b : ι → ℚ) (c : κ → ℚ) (k : Kind),
    Profile c k → ∀ (e : ι ↪ κ) (q : ℚ), 0 < q → (∀ x, c (e x) = q * b x) →
    cost b ≤ cost c ∧ (cost b = cost c ↔ Function.Surjective e ∨ Profile c .identity)) ∧
  ∀ (F : Type) [Field F] (A B C D : Pinned F) (T : Triple A B) (U : Triple C D),
    (Restriction T U False → inductionBound T ≤ inductionBound U) ∧
    (Restriction T U True → 0 < inductionBound U → inductionBound T < inductionBound U)

end Langlands.Stabilization.Descent.Nonstandard
