import Langlands.Endoscopy.Weighted.FilteredPole

/-! # The filtration of a positively graded polynomial law -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe t

variable {F : Type t} [Field F] {n : ℕ}

/-- Scalar dilation on the root spaces, indexed with multiplicities. -/
def dilate (w : Fin n → ℕ) (z : F) (x : Fin n → F) : Fin n → F :=
  fun j => z ^ w j * x j

/-- A polynomial multiplication with identity zero, a positive dilation
preserving it and a linear operator commuting with the dilation. -/
structure GradedLaw (F : Type t) [Field F] (n : ℕ) where
  w : Fin n → ℕ
  pos : ∀ j, 0 < w j
  p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F
  left : ∀ x j, MvPolynomial.eval (Sum.elim 0 x) (p j) = x j
  right : ∀ x j, MvPolynomial.eval (Sum.elim x 0) (p j) = x j
  graded : ∀ (z : F) x y j, MvPolynomial.eval (Sum.elim (dilate w z x) (dilate w z y)) (p j) =
    z ^ w j * MvPolynomial.eval (Sum.elim x y) (p j)
  L : Matrix (Fin n) (Fin n) F
  commute : ∀ z x, L.mulVec (dilate w z x) = dilate w z (L.mulVec x)

namespace GradedLaw
variable (D : GradedLaw F n)

def mul (x y : Fin n → F) : Fin n → F := fun j => MvPolynomial.eval (Sum.elim x y) (D.p j)

/-- Polynomial continuation of the inverse adjoint operator at parameter `z = 1 + t`. -/
def A : Matrix (Fin n) (Fin n) (Polynomial F) :=
  Matrix.of fun i j => (1 + Polynomial.X) ^ D.w i * Polynomial.C (D.L i j)

def Δ := displacement D.p D.A

end GradedLaw

/-- One filtration works for translations and for every parameter of the displacement. -/
def GradedLawStatement : Prop :=
  ∀ {F : Type t} [Field F] [Infinite F] {n : ℕ} (D : GradedLaw F n),
    (∀ t x, (D.A.map (Polynomial.eval t)).mulVec x = dilate D.w (1 + t) (D.L.mulVec x)) ∧
    (∃ t : F, (1 - D.A.map (Polynomial.eval t)).det ≠ 0) ∧
    ∃ (m : ℕ) (W : ℕ → Submodule F (Fin n → F)),
      W 0 = ⊤ ∧ W m = ⊥ ∧ Antitone W ∧
      (∀ i x y s r, s ∈ W i → r ∈ W i →
        D.mul (x+s) (y+r) - D.mul x y - (s+r) ∈ W (i+1)) ∧
      ∀ t : F, let B := 1 - D.A.map (Polynomial.eval t)
        (∀ i, ∀ s ∈ W i, B.mulVec s ∈ W i) ∧
        ∀ i x, ∀ s ∈ W i, D.Δ t (x+s) - D.Δ t x - B.mulVec s ∈ W (i+1)

end Langlands.Endoscopy.Weighted.Unramified.RankOne
