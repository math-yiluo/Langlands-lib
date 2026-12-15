import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic

/-! # The permutation sign in the disconnected Whittaker normalization -/

noncomputable section

namespace Langlands.Endoscopy.Real

open Equiv Multiplicative

universe u v

/-- Sign on a finite permutation set, as a complex character. The intended set
consists of the positive imaginary noncompact roots. -/
def whittakerSign {A : Type u} [Group A] {X : Type v} [Fintype X] [DecidableEq X]
    (σ : A →* Perm X) : A →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Perm.sign.comp σ)

/-- Number of orbits of a single permutation, including fixed points. -/
def rootOrbitCount {X : Type*} (s : Perm X) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid s))

/-- Positive roots `eᵢ ± eⱼ` of odd height in type D, with zero-based indices.
The Boolean distinguishes the two signs. -/
abbrev OddHeightD (n : ℕ) :=
  {ij : Fin n × Fin n // ij.1 < ij.2 ∧ (ij.2.val - ij.1.val) % 2 = 1} × Bool

/-- Changing the sign of the final coordinate interchanges the two roots of
each pair using that coordinate. -/
def finalCoordinateFlip (n : ℕ) : Perm (OddHeightD n) :=
  let f : OddHeightD n → OddHeightD n := fun x =>
    (x.1, if x.1.val.2.val + 1 = n then !x.2 else x.2)
  have hf : Function.Involutive f := by
    rintro ⟨ij, b⟩
    by_cases h : ij.val.2.val + 1 = n <;> simp [f, h]
  ⟨f, f, hf, hf⟩

/-- The order-two diagram action used for the full even orthogonal group. -/
def evenRootAction (n : ℕ) : Multiplicative (ZMod 2) →* Perm (OddHeightD n) where
  toFun a := if a.toAdd = 0 then 1 else finalCoordinateFlip n
  map_one' := rfl
  map_mul' a b := by
    have h : finalCoordinateFlip n * finalCoordinateFlip n = 1 := by
      ext x : 1
      exact (finalCoordinateFlip n).left_inv x
    have split : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = ofAdd 1 := by decide
    rcases split a with rfl | rfl <;> rcases split b with rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact h.symm

/-- The sign is the parity of the drop in the number of roots on passing to
orbits. In the type D model the outer involution causes a drop of `n / 2`. -/
def WhittakerSignStatement : Prop :=
  (∀ {A : Type u} [Group A] {X : Type v} [Fintype X] [DecidableEq X]
    (σ : A →* Perm X) (a : A),
    (whittakerSign σ a : ℂ) = (-1 : ℂ) ^ (Fintype.card X - rootOrbitCount (σ a))) ∧
  ∀ n : ℕ, Fintype.card (OddHeightD n) - rootOrbitCount (finalCoordinateFlip n) = n / 2 ∧
    (whittakerSign (evenRootAction n) (ofAdd 1) : ℂ) = (-1 : ℂ) ^ (n / 2)

end Langlands.Endoscopy.Real
