import Langlands.Group.Unitary.Classical

/-! # Column ε-Hermitian forms and the matrix isometry condition -/

noncomputable section

namespace Langlands.UnitaryGroup

open _root_.Matrix

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
  (c : E →ₐ[F] E) (hc : Function.Involutive c) (ε : ℤˣ) (J : Matrix ι ι E)
  (hJ : ∀ i j, J j i = ((ε : ℤ) : E) * c (J i j))

/-- The `ε`-Hermitian form on columns with Gram matrix `J` and scalar involution `c`. -/
def epsilonFormOf : EpsilonHermitianForm (ringInvo c hc) ε (ι → E) where
  toFun x y := x ⬝ᵥ (J *ᵥ fun j => c (y j))
  map_add_left' x y z := add_dotProduct x y _
  map_smul_left' a x y := smul_dotProduct a x _
  conj_swap' x y := by
    simp only [conj_ringInvo, dotProduct, mulVec, map_sum, map_mul, hc _, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hJ i j]
    ring

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem epsilonFormOf_one (h : Matrix.IsHermitianFor c J) :
    epsilonFormOf c hc 1 J (fun i j => by simpa using (h j i).symm) =
      hermitianFormOf c hc J h := rfl

omit [Fintype ι] in
private theorem map_single_column (j : ι) :
    (fun i => c ((Pi.single j 1 : ι → E) i)) = Pi.single j 1 := by
  ext i
  by_cases hij : i = j <;> simp [hij]

variable {c ε J}

omit [DecidableEq ι] in

theorem epsilonFormOf_apply (x y : ι → E) :
    epsilonFormOf c hc ε J hJ x y = x ⬝ᵥ (J *ᵥ fun j => c (y j)) := rfl

theorem epsilonFormOf_single_left (i : ι) (x : ι → E) :
    epsilonFormOf c hc ε J hJ (Pi.single i 1) x = (J *ᵥ fun j => c (x j)) i := by
  rw [epsilonFormOf_apply, single_one_dotProduct]

theorem epsilonFormOf_single_right (x : ι → E) (j : ι) :
    epsilonFormOf c hc ε J hJ x (Pi.single j 1) = x ⬝ᵥ J.col j := by
  have he := map_single_column c j
  rw [epsilonFormOf_apply, he, Matrix.mulVec_single_one]

theorem epsilonFormOf_axis {i j : ι} (hp : J i j ≠ 0) (hrow : ∀ l, l ≠ j → J i l = 0)
    (x : ι → E) : epsilonFormOf c hc ε J hJ (Pi.single i 1) x = 0 ↔ x j = 0 := by
  rw [epsilonFormOf_single_left]
  change ∑ l, J i l * c (x l) = 0 ↔ _
  rw [Finset.sum_eq_single j]
  · simp [hp]
  · intro l _ hl
    rw [hrow l hl, zero_mul]
  · simp

omit [DecidableEq ι] in
private theorem epsilonFormOf_mulVec (g : Matrix ι ι E) (x y : ι → E) :
    epsilonFormOf c hc ε J hJ (g *ᵥ x) (g *ᵥ y) =
      x ⬝ᵥ ((gᵀ * J * g.map c) *ᵥ fun j => c (y j)) := by
  have he : (fun i => c ((g *ᵥ y) i)) = g.map c *ᵥ fun j => c (y j) := by
    ext i; simp [Matrix.mulVec, dotProduct, map_sum]
  rw [epsilonFormOf_apply, he, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

/-- The matrix equation is equivalent to invariance on all pairs of columns. -/
theorem mem_ofForm_iff_epsilonFormOf (g : Matrix.GeneralLinearGroup ι E) :
    g ∈ ofForm c J ↔ ∀ x y, epsilonFormOf c hc ε J hJ (g.val *ᵥ x) (g.val *ᵥ y) =
      epsilonFormOf c hc ε J hJ x y := by
  rw [mem_ofForm_iff]
  constructor
  · intro hg x y
    rw [epsilonFormOf_mulVec, hg, epsilonFormOf_apply]
  · intro hg
    ext i j
    have h := hg (Pi.single i 1) (Pi.single j 1)
    have he := map_single_column c j
    rw [epsilonFormOf_mulVec] at h
    simpa only [epsilonFormOf_apply, he, Matrix.mulVec_single_one,
      single_one_dotProduct, Matrix.col_apply] using h

end Langlands.UnitaryGroup
