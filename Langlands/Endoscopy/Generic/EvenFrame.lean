import Langlands.Endoscopy.Generic.EvenOrbit

/-! # Hyperbolic frames in the even special orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal
open scoped _root_.Matrix

/-- A hyperbolic frame of length `m` extends to a determinant-one isometry
in the rational coordinates with discriminant parameter `d`. -/
def EvenFrameStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (m : ℕ) (d : Fˣ)
    (u w : Fin m → Space m F),
    (∀ i j, form m d (u i) (u j) = 0) →
    (∀ i j, form m d (w i) (w j) = 0) →
    (∀ i j, form m d (u i) (w j) = if i = j then 1 else 0) →
    ∃ g : evenPoints m d,
      (∀ i, g.val.val *ᵥ Pi.single (.inl (some i)) 1 = u i) ∧
      (∀ i, g.val.val *ᵥ Pi.single (.inr (some i)) 1 = w i)

end Langlands.Endoscopy.Generic
