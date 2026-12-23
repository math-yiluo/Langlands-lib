import Langlands.Endoscopy.Weighted.FilteredInverse
import Langlands.Endoscopy.Weighted.RankOneLimit

/-! # The pole order on one filtered radical -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe t

variable {F : Type t} [Field F] {n : ℕ} {κ : Type}

/-- A single denominator unit and a polynomial vector in the changed
coordinates, with a nonzero specialization as a polynomial at the wall. -/
def Pole (Δ : F → (Fin n → F) → Fin n → F) (f : (Fin n → F) → κ → F) (k : ℕ) : Prop :=
  ∃ (u : Polynomial F) (P : κ → Polynomial (MvPolynomial (Fin n) F)),
    u.eval 0 ≠ 0 ∧ Order P k k ∧ ∀ t x j,
      (P j).eval₂ (MvPolynomial.eval (Δ t x)) t = t ^ k * u.eval t * f x j

/-- Displacement in coordinates when the inverse adjoint action is
polynomial in the parameter measured from the wall. -/
def displacement (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) (Polynomial F)) (t : F) (x : Fin n → F) (j : Fin n) : F :=
  MvPolynomial.eval (Sum.elim (-((A.map (Polynomial.eval t)).mulVec x)) x) (p j)

/-- The vector has a well-defined nonnegative pole order in the changed
coordinates. The filtration itself can vary with the parameter. -/
def FilteredPoleStatement : Prop :=
  ∀ (F : Type t) [Field F] [Infinite F] (n d : ℕ)
    (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) (Polynomial F)),
    (∃ t : F, (1 - A.map (Polynomial.eval t)).det ≠ 0) →
    (∀ t : F, let L := 1 - A.map (Polynomial.eval t)
      L.det ≠ 0 → ∃ W : ℕ → Submodule F (Fin n → F),
        W 0 = ⊤ ∧ W d = ⊥ ∧ Antitone W ∧
        (∀ i, ∀ s ∈ W i, L.mulVec s ∈ W i) ∧
        ∀ i x, ∀ s ∈ W i, displacement p A t (x + s) - displacement p A t x - L.mulVec s ∈ W (i+1)) →
    ∀ (κ : Type) [Fintype κ] (f : κ → MvPolynomial (Fin n) F),
    (∃ j, MvPolynomial.eval 0 (f j) ≠ 0) →
    ∃! k, Pole (displacement p A) (fun x j => MvPolynomial.eval x (f j)) k

end Langlands.Endoscopy.Weighted.Unramified.RankOne
