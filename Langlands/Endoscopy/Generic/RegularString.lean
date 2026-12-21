import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # A long string adapted to the form -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped _root_.Matrix

/-- A skew raising operator with a string of codimension at most one has a
string with signed antidiagonal Gram matrix. In codimension one the string
must have length at least two. -/
def RegularStringStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : F →+* F) (b X H L : Matrix ι ι F) (n : ℕ),
    (Fintype.card ι = n + 1 ∨ (0 < n ∧ Fintype.card ι = n + 2)) →
    IsUnit b → (X.map σ)ᵀ * b + b * X = 0 → (H.map σ)ᵀ * b + b * H = 0 →
    X ^ (n+1) = 0 → X ^ n ≠ 0 → X * L - L * X = H →
    H * X - X * H = (2 : F) • X → H * L - L * H = -((2 : F) • L) →
    ∃ (v : ι → F) (c : F), c ≠ 0 ∧ ∀ i j : ℕ,
      (σ ∘ (X ^ i *ᵥ v)) ⬝ᵥ b *ᵥ (X ^ j *ᵥ v) =
        if i + j = n then (-1) ^ i * c else 0

end Langlands.Endoscopy.Generic
