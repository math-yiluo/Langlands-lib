import Langlands.Endoscopy.Classical.EvenOrthogonal

/-! # The fixed centre of the even orthogonal dual in elliptic endoscopy -/

namespace Langlands.Stabilization.Global

open Endoscopy.EvenOrthogonal

universe u

/-- In dimension `2m + 2`, with nontrivial discriminant required in dimension two,
the Galois-fixed central elements of the complex dual are the two scalar signs.
Here `η` acts through the middle swap, independently of the outer twist. -/
def EvenFixedCentreStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] (m : ℕ) (η : Γ →* ℤˣ), (m = 0 → η ≠ 1) →
    let Z := {z : dual m | z ∈ Subgroup.center (dual m) ∧ ∀ γ, twist m η γ z = z}
    Nat.card Z = 2 ∧
      ∀ z : dual m, z ∈ Z ↔
        (∀ v, z.val.val v = v) ∨ (∀ v, z.val.val v = -v)

end Langlands.Stabilization.Global
