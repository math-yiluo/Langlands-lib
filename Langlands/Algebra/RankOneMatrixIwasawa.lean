import Langlands.Algebra.RankOneMatrixParabolic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The rank-one matrix Iwasawa decomposition in a Witt basis -/

set_option autoImplicit false

namespace Langlands.Algebra.RankOneMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- Simultaneous transposition of the two isotropic coordinates in the rows and columns. -/
def swapCoordinates (a b : ι) : Mat ≃ₐ[ℂ] Mat :=
  Matrix.reindexAlgEquiv ℂ ℂ (Equiv.swap a b)

@[simp] theorem swapCoordinates_apply (a b : ι) (X : Mat) (i j : ι) :
    swapCoordinates a b X i j = X (Equiv.swap a b i) (Equiv.swap a b j) := by
  simp [swapCoordinates, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]

omit [Fintype ι] in
@[simp] theorem weight_swap {a b : ι} (hab : a ≠ b) (i : ι) :
    weight a b (Equiv.swap a b i) = -weight a b i := by
  by_cases ha : i = a
  · subst i
    simp [hab]
  by_cases hb : i = b
  · subst i
    simp [hab]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb, weight, ha, hb]

/-- The complexified compact Lie subalgebra in the Witt basis, fixed by the interchange of
the isotropic coordinates. -/
def compact (a b : ι) : LieSubalgebra ℂ Mat where
  carrier := {X | swapCoordinates a b X = X}
  zero_mem' := map_zero _
  add_mem' {X Y} hX hY := by
    change swapCoordinates a b (X + Y) = X + Y
    rw [map_add, hX, hY]
  smul_mem' c X hX := by
    change swapCoordinates a b (c • X) = c • X
    rw [map_smul, hX]
  lie_mem' {X Y} hX hY := by
    change swapCoordinates a b X = X at hX
    change swapCoordinates a b Y = Y at hY
    change swapCoordinates a b ⁅X, Y⁆ = ⁅X, Y⁆
    simp only [Ring.lie_def, map_sub, map_mul, hX, hY]

theorem mem_compact {a b : ι} {X : Mat} :
    X ∈ compact a b ↔ swapCoordinates a b X = X :=
  Iff.rfl

private noncomputable def compactPart (a b : ι) (X : Mat) : Mat :=
  Matrix.of fun i j =>
    if weight a b i < weight a b j then X i j
    else if weight a b j < weight a b i then swapCoordinates a b X i j
    else (X i j + swapCoordinates a b X i j) / 2

private theorem compactPart_mem {a b : ι} (hab : a ≠ b) (X : Mat) :
    compactPart a b X ∈ compact a b := by
  rw [mem_compact]
  ext i j
  simp only [swapCoordinates_apply, compactPart, Matrix.of_apply, weight_swap hab,
    Equiv.swap_apply_self, neg_lt_neg_iff]
  rcases lt_trichotomy (weight a b i) (weight a b j) with h | h | h
  · simp [h, h.asymm]
  · simp [h, add_comm]
  · simp [h, h.asymm]

private theorem sub_compactPart_mem_positive {a b : ι} (hab : a ≠ b) (X : Mat) :
    X - compactPart a b X - ((X a a - X b b) / 2) • splitElement a b ∈ positive a b := by
  rw [mem_positive]
  intro i j h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, compactPart, Matrix.of_apply,
    swapCoordinates_apply]
  rcases lt_or_eq_of_le h with hlt | heq
  · have hne : i ≠ j := fun hij => by subst j; exact (lt_irrefl _) hlt
    simp [hlt, splitElement, Matrix.diagonal_apply_ne _ hne]
  · simp only [heq, lt_self_iff_false, ite_false]
    by_cases hia : i = a
    · subst i
      have hja : j = a := by
        by_contra hja
        have := weight_le_zero (b := b) hja
        rw [weight_left] at heq
        omega
      subst j
      simp [splitElement]
      ring
    by_cases hib : i = b
    · subst i
      have hjb : j = b := by
        by_contra hjb
        have := zero_le_weight (a := a) hjb
        rw [weight_right hab] at heq
        omega
      subst j
      simp [splitElement, hab, Int.cast_neg]
      ring
    have hja : j ≠ a := by
      rintro rfl
      have := weight_le_zero (b := b) hia
      rw [weight_left] at heq
      omega
    have hjb : j ≠ b := by
      rintro rfl
      have := zero_le_weight (a := a) hib
      rw [weight_right hab] at heq
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hja hjb]
    have hd : splitElement a b i j = 0 := by
      by_cases hij : i = j
      · subst j
        simp [splitElement, weight, hia, hib]
      · exact Matrix.diagonal_apply_ne _ hij
    rw [hd, mul_zero, sub_zero]
    ring

/-- Iwasawa decomposition of the complex matrix Lie algebra in the Witt basis. -/
theorem exists_positive_smul_splitElement_add_compact {a b : ι} (hab : a ≠ b) (X : Mat) :
    ∃ (N : positive a b) (c : ℂ) (K : compact a b), X = (N : Mat) + c • splitElement a b + K := by
  let c := (X a a - X b b) / 2
  exact ⟨⟨X - compactPart a b X - c • splitElement a b,
    sub_compactPart_mem_positive hab X⟩, c, ⟨compactPart a b X, compactPart_mem hab X⟩, by
      change X = X - compactPart a b X - c • splitElement a b + c • splitElement a b +
        compactPart a b X
      rw [sub_add_cancel, sub_add_cancel]⟩

/-- The centralizer of the split element has entries only between coordinates of equal
weight. -/
theorem lie_splitElement_eq_zero_iff (a b : ι) (X : Mat) :
    ⁅splitElement a b, X⁆ = 0 ↔
      ∀ i j, weight a b i ≠ weight a b j → X i j = 0 := by
  constructor
  · intro h i j hij
    have hentry := congrArg (fun A : Mat => A i j) h
    rw [lie_splitElement_apply, Matrix.zero_apply] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hij))
  · intro h
    ext i j
    rw [lie_splitElement_apply, Matrix.zero_apply]
    by_cases hij : weight a b i = weight a b j
    · simp [hij]
    · rw [h i j hij, mul_zero]

theorem span_integral_splitElement_eigenvectors (a b : ι) :
    Submodule.span ℂ {Y : Mat | ∃ d : ℤ, ⁅splitElement a b, Y⁆ = (d : ℂ) • Y} = ⊤ := by
  apply top_unique
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨weight a b i - weight a b j,
    lie_splitElement_single a b i j _⟩

end Langlands.Algebra.RankOneMatrix
