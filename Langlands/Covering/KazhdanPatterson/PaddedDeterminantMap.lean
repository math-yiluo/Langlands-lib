import Langlands.Covering.KazhdanPatterson.CoordinateComposition
import Langlands.Covering.KazhdanPatterson.DeterminantPadding
import Langlands.Covering.KazhdanPatterson.IntervalPermutations

/-! # Completing the partial determinant padding -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

variable {r s : ℕ} {R : Type*} [CommRing R]

/-- Appending the inverse determinant of the partial padding gives the full padded matrix. -/
theorem determinantPaddingEmbedding_snoc (t : Fin s → ℤ) (z : ℤ) (ht : ∑ i, Fin.snoc t z i = -1) :
    determinantPaddingEmbedding (R := R) (r := r) (Fin.snoc t z) ht =
      determinantEmbedding.comp (partialDeterminantPadding t) := by
  apply MonoidHom.ext
  intro g
  let f : Fin r ⊕ Fin s ≃ Fin (r + s) := finSumFinEquiv
  let f' : Fin r ⊕ Fin (s + 1) ≃ Fin (r + s + 1) := finSumFinEquiv
  let p := partialDeterminantPadding t g
  let G : SpecialLinearGroup (Fin (r + s + 1)) R := determinantPaddingEmbedding (Fin.snoc t z) ht g
  have he : -(1 + ∑ i, t i) = z := by
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at ht
    omega
  have hd : (determinant p)⁻¹ = determinant g ^ z := by
    rw [show determinant p = determinant g ^ (1 + ∑ i, t i) from determinant_partialDeterminantPadding t g,
      ← zpow_neg, he]
  have hbase (i j : Fin r ⊕ Fin s) : G (f i).castSucc (f j).castSucc = p (f i) (f j) := by
    change G (f i).castSucc (f j).castSucc = (partialDeterminantPadding t g).val (f i) (f j)
    rw [partialDeterminantPadding_val]
    simp only [f, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j => exact determinantPaddingEmbedding_inl (Fin.snoc t z) ht g i j
      | inr j => exact (determinantPaddingEmbedding_cross (Fin.snoc t z) ht g i j.castSucc).1
    | inr i =>
      cases j with
      | inl j => exact (determinantPaddingEmbedding_cross (Fin.snoc t z) ht g j i.castSucc).2
      | inr j =>
        change G (f' (Sum.inr i.castSucc)) (f' (Sum.inr j.castSucc)) = _
        rw [determinantPaddingEmbedding_inr]
        simp only [Fin.snoc_castSucc, Fin.castSucc_inj, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
  have hcross (i : Fin r ⊕ Fin s) :
      G (f i).castSucc (Fin.last (r + s)) = 0 ∧ G (Fin.last (r + s)) (f i).castSucc = 0 := by
    cases i with
    | inl i => exact determinantPaddingEmbedding_cross (Fin.snoc t z) ht g i (Fin.last s)
    | inr i =>
      change G (f' (Sum.inr i.castSucc)) (f' (Sum.inr (Fin.last s))) = 0 ∧
        G (f' (Sum.inr (Fin.last s))) (f' (Sum.inr i.castSucc)) = 0
      rw [determinantPaddingEmbedding_inr, determinantPaddingEmbedding_inr]
      simp only [Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last i), ite_false, and_self]
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change G i j = determinantEmbedding p i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · have hlast : G (Fin.last (r + s)) (Fin.last (r + s)) = ((determinant p)⁻¹).val := by
      rw [hd]
      change G (f' (Sum.inr (Fin.last s))) (f' (Sum.inr (Fin.last s))) = _
      rw [determinantPaddingEmbedding_inr, Fin.snoc_last, ite_eq_left rfl]
    exact hlast.trans (determinantEmbedding_last p).symm
  · rename_i j
    obtain ⟨j, rfl⟩ := f.surjective j
    exact (hcross j).2.trans (determinantEmbedding_cross p (f j)).2.symm
  · rename_i i
    obtain ⟨i, rfl⟩ := f.surjective i
    exact (hcross i).1.trans (determinantEmbedding_cross p (f i)).1.symm
  · rename_i i j
    rw [determinantEmbedding_castSucc]
    obtain ⟨i, rfl⟩ := f.surjective i
    obtain ⟨j, rfl⟩ := f.surjective j
    exact hbase i j

variable {F : Type*} [Field F]

private theorem coordinateMatrixEmbedding_first (A : Matrix (Fin r) (Fin r) F) :
    coordinateMatrixEmbedding (intervalCoordinateEmbedding 0 (by omega : 0 + r ≤ r + s)) A =
      (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin s) (Fin s) F)).reindex finSumFinEquiv finSumFinEquiv := by
  let I := intervalCoordinateEmbedding 0 (by omega : 0 + r ≤ r + s)
  let f : Fin r ⊕ Fin s ≃ Fin (r + s) := finSumFinEquiv
  have hf (i : Fin r) : f (Sum.inl i) = I i := Fin.ext (Nat.zero_add i.val).symm
  have ho (j : Fin s) : f (Sum.inr j) ∉ Set.range I := by
    rintro ⟨i, hi⟩
    rw [← hf] at hi
    exact Sum.inl_ne_inr (f.injective hi)
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := f.surjective i
  obtain ⟨j, rfl⟩ := f.surjective j
  change coordinateMatrixEmbedding I A (f i) (f j) = (Matrix.fromBlocks A 0 0 1).reindex f f (f i) (f j)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j => rw [hf, hf, coordinateMatrixEmbedding_apply_inside, Matrix.fromBlocks_apply₁₁]
    | inr j => rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ (Or.inr (ho j))]; simp [f.injective.eq_iff]
  | inr i =>
    rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ (Or.inl (ho i))]
    cases j <;> simp [Matrix.one_apply, f.injective.eq_iff]

private theorem coordinateMatrixEmbedding_tail (A : Matrix (Fin s) (Fin s) F) :
    coordinateMatrixEmbedding (intervalCoordinateEmbedding r (le_refl (r + s))) A =
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0 A).reindex finSumFinEquiv finSumFinEquiv := by
  let I := intervalCoordinateEmbedding r (le_refl (r + s))
  let f : Fin r ⊕ Fin s ≃ Fin (r + s) := finSumFinEquiv
  have hf (i : Fin s) : f (Sum.inr i) = I i := rfl
  have ho (j : Fin r) : f (Sum.inl j) ∉ Set.range I := by
    rintro ⟨i, hi⟩
    rw [← hf] at hi
    exact Sum.inr_ne_inl (f.injective hi)
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := f.surjective i
  obtain ⟨j, rfl⟩ := f.surjective j
  change coordinateMatrixEmbedding I A (f i) (f j) = (Matrix.fromBlocks 1 0 0 A).reindex f f (f i) (f j)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ (Or.inl (ho i))]
    cases j <;> simp [Matrix.one_apply, f.injective.eq_iff]
  | inr i =>
    cases j with
    | inl j => rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ (Or.inr (ho j))]; simp [f.injective.eq_iff]
    | inr j => rw [hf, hf, coordinateMatrixEmbedding_apply_inside, Matrix.fromBlocks_apply₂₂]

/-- The partial padding is the product of the original block and the diagonal of powers. -/
theorem partialDeterminantPadding_eq_blockProduct (t : Fin s → ℤ) (g : GeneralLinear r F) :
    partialDeterminantPadding t g =
      glCoordinateEmbedding (intervalCoordinateEmbedding 0 (by omega : 0 + r ≤ r + s)) g *
      glCoordinateEmbedding (intervalCoordinateEmbedding r (le_refl (r + s)))
        (diagonalUnits fun i => determinant g ^ t i) := by
  apply Units.ext
  change (partialDeterminantPadding t g).val = coordinateMatrixEmbedding _ g.val * coordinateMatrixEmbedding _ _
  rw [partialDeterminantPadding_val, coordinateMatrixEmbedding_first, coordinateMatrixEmbedding_tail]
  let f := Matrix.reindexRingEquiv F (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s))
  let A := Matrix.diagonal (fun i => ((determinant g ^ t i : Fˣ) : F))
  change f (Matrix.fromBlocks g.val 0 0 A) = f (Matrix.fromBlocks g.val 0 0 1) * f (Matrix.fromBlocks 1 0 0 A)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp only [mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, one_mul]

variable {A : Type*} [CommGroup A]

/-- Pull a special-linear cocycle back along the full determinant padding. -/
def paddedDeterminantCocycle (C : CentralTwoCocycle (SpecialLinearGroup (Fin (r + s)) F) A)
    (t : Fin s → ℤ) (ht : ∑ i, t i = -1) : CentralTwoCocycle (GeneralLinear r F) A :=
  C.pullback (determinantPaddingEmbedding t ht)

/-- The completed padding pullback factors through the partial general linear matrix. -/
theorem paddedDeterminantCocycle_snoc_apply (C : CentralTwoCocycle (SpecialLinearGroup (Fin (r + s + 1)) F) A)
    (t : Fin s → ℤ) (z : ℤ) (ht : ∑ i, Fin.snoc t z i = -1) (g h : GeneralLinear r F) :
    paddedDeterminantCocycle (r := r) (s := s + 1) C (Fin.snoc t z) ht (g, h) =
      C.pullback determinantEmbedding (partialDeterminantPadding t g, partialDeterminantPadding t h) := by
  simp only [paddedDeterminantCocycle, determinantPaddingEmbedding_snoc, CentralTwoCocycle.pullback_apply,
    MonoidHom.comp_apply]

end Langlands.KazhdanPatterson
