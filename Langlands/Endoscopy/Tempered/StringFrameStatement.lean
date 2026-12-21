import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Nilpotent.Defs

/-! # Paired matrices for a skew raising operator -/

namespace Langlands.Endoscopy.Tempered
open Module

/-- A basis with prescribed sets of entries for the Gram matrix and
the matrix obtained by applying the raising operator in the second slot. -/
def StringFrameStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : LinearMap.BilinForm F V) (E H L : End F V) (A : Set F),
    B.IsRefl → B.Nondegenerate →
    (∀ x y, B (E x) y = -B x (E y)) → (∀ x y, B (H x) y = -B x (H y)) →
    (∀ x y, B (L x) y = -B x (L y)) →
    IsNilpotent E → IsNilpotent L → E * L - L * E = H →
    H * E - E * H = (2 : F) • E → H * L - L * H = -((2 : F) • L) →
    0 ∈ A → 1 ∈ A → (∀ x ∈ A, -x ∈ A) →
    (∀ x : F, x ≠ 0 → ∃ t : F, t ≠ 0 ∧ t * (t * x) ∈ A) →
    ∃ v : Basis (Fin (finrank F V)) F V, ∀ i j,
      B (v i) (v j) ∈ A ∧ B (v i) (E (v j)) ∈ A

end Langlands.Endoscopy.Tempered
