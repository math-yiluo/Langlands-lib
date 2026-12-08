import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFirstOrder

/-!
# Minors of the last rows on the open cell

The minors of the last `a + 1` rows of a matrix with the columns `0, …, a - 1, b`: at the point
`w₀⁻¹ n(x)` of the open cell such a minor is the entry `n(x)_{a b}`, and left multiplication by
an upper triangular matrix multiplies it by the product of the last `a + 1` diagonal entries.
See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ

/-- The rows `r - 1, r - 2, …, r - 1 - a`. -/
def rowRev (a : Fin r) (i : Fin ((a : ℕ) + 1)) : Fin r := ⟨r - 1 - i, by have := a.isLt; omega⟩

/-- The columns `0, …, a - 1, b`. -/
def colSel (a b : Fin r) (j : Fin ((a : ℕ) + 1)) : Fin r :=
  if h : (j : ℕ) < a then ⟨j, by have := a.isLt; omega⟩ else b

/-- The minor of the rows `r - 1, …, r - 1 - a` and the columns `0, …, a - 1, b`. -/
def minorFn (a b : Fin r) (g : M) : ℂ :=
  (Matrix.of fun i j : Fin ((a : ℕ) + 1) => g (rowRev a i) (colSel a b j)).det

theorem rowRev_injective (a : Fin r) : Function.Injective (rowRev a) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [rowRev] at this
  have hi := i.isLt; have hj := j.isLt; have ha := a.isLt
  ext; omega

theorem weylLong_mul_apply (A : M) (p q : Fin r) :
    (((weylLong r ℂ : G) : M) * A) p q = A p.rev q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p.rev]
  · simp [weylLong_entry]
  · intro c _ hc
    simp only [weylLong_entry, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro h
    exact absurd (by rw [← h, Fin.rev_rev]) hc
  · simp

theorem minorFn_weylLong_unipMat {a b : Fin r} (hab : a ≤ b) (x : Coord r → ℂ) :
    minorFn a b (((weylLong r ℂ : G) : M) * unipMat x) = unipMat x a b := by
  have hrev : ∀ i : Fin ((a : ℕ) + 1), (rowRev a i).rev = ⟨i, by have := a.isLt; omega⟩ := by
    intro i
    ext
    simp only [rowRev, Fin.val_rev]
    have := i.isLt; have := a.isLt
    omega
  unfold minorFn
  simp_rw [weylLong_mul_apply, hrev]
  rw [Matrix.det_of_upperTriangular]
  · rw [Fin.prod_univ_castSucc]
    have h1 : ∀ i : Fin (a : ℕ), unipMat x ⟨(Fin.castSucc i : ℕ), by have := a.isLt; omega⟩
        (colSel a b (Fin.castSucc i)) = 1 := by
      intro i
      have hi : ((Fin.castSucc i : Fin ((a : ℕ) + 1)) : ℕ) < a := by simp
      simp only [colSel, hi, dite_true]
      rw [unipMat_apply]
      simp
    simp only [Matrix.of_apply, h1, Finset.prod_const_one, one_mul]
    have hl : ((Fin.last (a : ℕ)) : ℕ) = a := by simp
    simp only [colSel, hl, lt_irrefl, dite_false]
  · intro i j hij
    change j < i at hij
    simp only [Matrix.of_apply]
    have hj : (j : ℕ) < a := by have := i.isLt; have : (j : ℕ) < i := hij; omega
    simp only [colSel, hj, dite_true]
    rw [unipMat_apply]
    have hlt : ¬ ((⟨i, by have := a.isLt; omega⟩ : Fin r) < ⟨j, by have := a.isLt; omega⟩) := by
      rw [Fin.lt_def]; simp only; have : (j : ℕ) < i := hij; omega
    have hne : (⟨i, by have := a.isLt; omega⟩ : Fin r) ≠ ⟨j, by have := a.isLt; omega⟩ := by
      intro h; have := congrArg Fin.val h; simp only at this; have : (j : ℕ) < i := hij; omega
    simp [hlt, hne]

/-- Left multiplication by `diag(α) u` multiplies the minor by `∏ α` over the last rows. -/
theorem minorFn_iwasawa (a b : Fin r) (α : Fin r → ℂˣ) (u : upperUnipotent r ℂ) (g : M) :
    minorFn a b (((Iwasawa.diagonalUnits α * (u : G) : G) : M) * g) =
      (∏ i : Fin ((a : ℕ) + 1), (α (rowRev a i) : ℂ)) * minorFn a b g := by
  set U : M := ((u : G) : M) with hU
  have hUt : ∀ p c : Fin r, c < p → U p c = 0 := fun p c h => u.2.1 h
  have hUd : ∀ p : Fin r, U p p = 1 := u.2.2
  -- reindexing the inner sum over the last rows
  have hsum : ∀ (i : Fin ((a : ℕ) + 1)) (q : Fin r),
      ∑ c : Fin r, U (rowRev a i) c * g c q =
        ∑ i' : Fin ((a : ℕ) + 1), U (rowRev a i) (rowRev a i') * g (rowRev a i') q := by
    intro i q
    rw [← Finset.sum_image (f := fun c => U (rowRev a i) c * g c q)
      (fun i₁ _ i₂ _ h => rowRev_injective a h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    have hlt : c < rowRev a i := by
      rw [Fin.lt_def]
      by_contra hcon
      apply hc
      refine Finset.mem_image.mpr ⟨⟨r - 1 - c, by have := c.isLt; have := i.isLt; simp [rowRev] at hcon; omega⟩,
        Finset.mem_univ _, ?_⟩
      ext; simp only [rowRev]; have := c.isLt; omega
    rw [hUt _ _ hlt, zero_mul]
  have hmat : (Matrix.of fun i j : Fin ((a : ℕ) + 1) =>
      (((Iwasawa.diagonalUnits α * (u : G) : G) : M) * g) (rowRev a i) (colSel a b j)) =
      Matrix.diagonal (fun i => (α (rowRev a i) : ℂ)) *
        ((Matrix.of fun i i' : Fin ((a : ℕ) + 1) => U (rowRev a i) (rowRev a i')) *
          Matrix.of fun i j : Fin ((a : ℕ) + 1) => g (rowRev a i) (colSel a b j)) := by
    ext i j
    rw [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul, Matrix.of_apply,
      Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [hsum]
  have hdetU : (Matrix.of fun i i' : Fin ((a : ℕ) + 1) => U (rowRev a i) (rowRev a i')).det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · simp [hUd]
    · intro i i' h
      have h' : i < i' := h
      simp only [Matrix.of_apply]
      apply hUt
      rw [Fin.lt_def]
      have : (i : ℕ) < i' := h'
      simp only [rowRev]
      have := i.isLt; have := a.isLt
      omega
  unfold minorFn
  rw [hmat, Matrix.det_mul, Matrix.det_mul, hdetU, one_mul, Matrix.det_diagonal]

end Langlands.KazhdanPatterson.SeminormBound
