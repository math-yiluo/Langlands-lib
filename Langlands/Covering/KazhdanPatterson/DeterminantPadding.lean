import Langlands.Group.GL.Basic
import Langlands.Group.GL.IntegralSubgroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq

/-! # Padded determinant embeddings and their twisting exponents -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open Matrix (SpecialLinearGroup)
open scoped BigOperators

/-- A finite product of integer powers of one element is its power by the sum. -/
theorem prod_const_zpow {ι M : Type*} [CommGroup M] (S : Finset ι) (a : M)
    (t : ι → ℤ) : (∏ i ∈ S, a ^ t i) = a ^ (∑ i ∈ S, t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

section Embedding

variable {R : Type*} [CommRing R] {r s : ℕ} (t : Fin s → ℤ)

private def paddingDiagonal : GeneralLinear r R →* Matrix (Fin s) (Fin s) R :=
  (Matrix.diagonalRingHom (Fin s) R).toMonoidHom.comp
    { toFun := fun g i => ((determinant g ^ t i : Rˣ) : R)
      map_one' := by funext i; simp
      map_mul' := fun g h => by funext i; simp [mul_zpow] }

@[simp]
private theorem paddingDiagonal_apply (g : GeneralLinear r R) :
    paddingDiagonal t g = Matrix.diagonal (fun i => ((determinant g ^ t i : Rˣ) : R)) := rfl

private def paddingMatrix (g : GeneralLinear r R) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
  Matrix.fromBlocks g.val 0 0 (paddingDiagonal t g)

private theorem paddingMatrix_det (ht : ∑ i, t i = -1) (g : GeneralLinear r R) :
    (paddingMatrix t g).det = 1 := by
  rw [paddingMatrix, Matrix.det_fromBlocks_zero₂₁, paddingDiagonal_apply, Matrix.det_diagonal]
  change ((determinant g : Rˣ) : R) * ∏ i, Units.coeHom R (determinant g ^ t i) = 1
  rw [← map_prod (Units.coeHom R), prod_const_zpow, ht, zpow_neg_one]
  exact (determinant g).val_inv

private def reindexedPaddingMatrix : GeneralLinear r R →* Matrix (Fin (r + s)) (Fin (r + s)) R where
  toFun g := (paddingMatrix t g).reindex finSumFinEquiv finSumFinEquiv
  map_one' := by
    change Matrix.reindexRingEquiv R finSumFinEquiv (paddingMatrix t (1 : GeneralLinear r R)) = 1
    rw [paddingMatrix, Units.val_one, map_one, Matrix.fromBlocks_one, map_one]
  map_mul' g h := by
    let e := Matrix.reindexRingEquiv R (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s))
    change e (paddingMatrix t (g * h)) = e (paddingMatrix t g) * e (paddingMatrix t h)
    rw [← map_mul]
    congr 1
    simp only [paddingMatrix, Units.val_mul, map_mul, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Append determinant powers to a general linear matrix with no constraint on their sum. -/
def partialDeterminantPadding : GeneralLinear r R →* GeneralLinear (r + s) R :=
  (reindexedPaddingMatrix t).toHomUnits

/-- The actual matrix of the partial padding is the original matrix and the diagonal of powers. -/
theorem partialDeterminantPadding_val (g : GeneralLinear r R) :
    (partialDeterminantPadding t g).val =
      (Matrix.fromBlocks g.val 0 0 (Matrix.diagonal fun i => ((determinant g ^ t i : Rˣ) : R))).reindex
        finSumFinEquiv finSumFinEquiv := rfl

/-- The determinant includes the original determinant and all retained powers. -/
theorem determinant_partialDeterminantPadding (g : GeneralLinear r R) :
    determinant (partialDeterminantPadding t g) = determinant g ^ (1 + ∑ i, t i) := by
  apply Units.ext
  change ((paddingMatrix t g).reindex finSumFinEquiv finSumFinEquiv).det = _
  rw [Matrix.det_reindex_self, paddingMatrix, Matrix.det_fromBlocks_zero₂₁, paddingDiagonal_apply, Matrix.det_diagonal]
  change (determinant g).val * ∏ i, Units.coeHom R (determinant g ^ t i) = _
  rw [← map_prod (Units.coeHom R), prod_const_zpow, zpow_add, zpow_one, Units.val_mul]
  rfl

/-- Append the determinant powers with exponents summing to `−1`, yielding a special
linear matrix of the enlarged rank. -/
def determinantPaddingEmbedding (ht : ∑ i, t i = -1) :
    GeneralLinear r R →* SpecialLinearGroup (Fin (r + s)) R where
  toFun g := ⟨reindexedPaddingMatrix t g, by
    change ((paddingMatrix t g).reindex finSumFinEquiv finSumFinEquiv).det = 1
    rw [Matrix.det_reindex_self, paddingMatrix_det t ht]⟩
  map_one' := Subtype.ext ((reindexedPaddingMatrix t).map_one)
  map_mul' g h := Subtype.ext ((reindexedPaddingMatrix t).map_mul g h)

@[simp]
theorem determinantPaddingEmbedding_inl (ht : ∑ i, t i = -1) (g : GeneralLinear r R)
    (i j : Fin r) :
    determinantPaddingEmbedding t ht g (finSumFinEquiv (Sum.inl i))
      (finSumFinEquiv (Sum.inl j)) = g i j := by
  change (paddingMatrix t g).reindex finSumFinEquiv finSumFinEquiv _ _ = _
  simp [Matrix.reindex_apply, paddingMatrix]

@[simp]
theorem determinantPaddingEmbedding_inr (ht : ∑ i, t i = -1) (g : GeneralLinear r R)
    (i j : Fin s) :
    determinantPaddingEmbedding t ht g (finSumFinEquiv (Sum.inr i))
      (finSumFinEquiv (Sum.inr j)) = if i = j then ((determinant g ^ t i : Rˣ) : R) else 0 := by
  change (paddingMatrix t g).reindex finSumFinEquiv finSumFinEquiv _ _ = _
  simp [Matrix.reindex_apply, paddingMatrix, Matrix.diagonal_apply]

/-- The entries crossing between the original and appended blocks are zero. -/
theorem determinantPaddingEmbedding_cross (ht : ∑ i, t i = -1) (g : GeneralLinear r R)
    (i : Fin r) (j : Fin s) :
    determinantPaddingEmbedding t ht g (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0 ∧
      determinantPaddingEmbedding t ht g (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inl i)) = 0 := by
  change (paddingMatrix t g).reindex finSumFinEquiv finSumFinEquiv _ _ = 0 ∧
    (paddingMatrix t g).reindex finSumFinEquiv finSumFinEquiv _ _ = 0
  simp [Matrix.reindex_apply, paddingMatrix]

theorem determinantPaddingEmbedding_injective (ht : ∑ i, t i = -1) :
    Function.Injective (determinantPaddingEmbedding (r := r) (R := R) t ht) := by
  intro g h he
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simpa only [determinantPaddingEmbedding_inl] using congrArg
    (fun a : SpecialLinearGroup (Fin (r + s)) R =>
      a (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))) he

private theorem determinant_mem_subring (O : Subring R) (g : GeneralLinear r R)
    (hg : ∀ i j, g i j ∈ O) : ((determinant g : Rˣ) : R) ∈ O := by
  change g.val.det ∈ O
  rw [Matrix.det_apply]
  exact O.sum_mem fun p _ => O.zsmul_mem (O.prod_mem fun i _ => hg (p i) i) _

/-- The determinant of an integral matrix is a unit of the coefficient subring. -/
theorem determinant_mem_unitSubgroup (O : Subring R) {g : GeneralLinear r R}
    (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin r) O) :
    determinant g ∈ O.toSubmonoid.units := by
  change ((determinant g : Rˣ) : R) ∈ O ∧ (((determinant g)⁻¹ : Rˣ) : R) ∈ O
  obtain ⟨hg, hInv⟩ := (GeneralLinearGroup.mem_integralSubgroup (Fin r) O g).mp hg
  exact ⟨determinant_mem_subring O g hg, (map_inv determinant g) ▸ determinant_mem_subring O g⁻¹ hInv⟩

private theorem paddingMatrix_mem_subring (O : Subring R) {g : GeneralLinear r R}
    (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin r) O) (i j : Fin r ⊕ Fin s) :
    paddingMatrix t g i j ∈ O := by
  obtain ⟨h, _⟩ := (GeneralLinearGroup.mem_integralSubgroup (Fin r) O g).mp hg
  cases i <;> cases j <;> simp only [paddingMatrix, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · exact h _ _
  · exact O.zero_mem
  · exact O.zero_mem
  · rw [paddingDiagonal_apply, Matrix.diagonal_apply]
    split
    · exact (O.toSubmonoid.units.zpow_mem (determinant_mem_unitSubgroup O hg) _).1
    · exact O.zero_mem

/-- The padded embedding takes integral points to integral points. -/
theorem determinantPaddingEmbedding_mem_integral (ht : ∑ i, t i = -1) (O : Subring R)
    {g : GeneralLinear r R} (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin r) O) :
    SpecialLinearGroup.toGL (determinantPaddingEmbedding t ht g) ∈
      GeneralLinearGroup.integralSubgroup (Fin (r + s)) O := by
  let f := SpecialLinearGroup.toGL.comp (determinantPaddingEmbedding (r := r) (R := R) t ht)
  change f g ∈ GeneralLinearGroup.integralSubgroup (Fin (r + s)) O
  apply (GeneralLinearGroup.mem_integralSubgroup (Fin (r + s)) O (f g)).mpr
  have h (a : GeneralLinear r R) (ha : a ∈ GeneralLinearGroup.integralSubgroup (Fin r) O)
      (i j : Fin (r + s)) : f a i j ∈ O :=
    paddingMatrix_mem_subring t O ha (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  refine ⟨h g hg, fun i j => ?_⟩
  rw [← map_inv f]
  exact h g⁻¹ (inv_mem hg) i j

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The padded determinant embedding is continuous for the matrix topologies. -/
theorem continuous_determinantPaddingEmbedding (ht : ∑ i, t i = -1) :
    Continuous (determinantPaddingEmbedding (R := R) (r := r) t ht) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun g : GeneralLinear r R => ((paddingMatrix t g).reindex finSumFinEquiv finSumFinEquiv) i j)
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    paddingMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · exact (GeneralLinear.entry (R := R) i j).continuous
  · exact continuous_const
  · exact continuous_const
  · simp only [paddingDiagonal_apply, Matrix.diagonal_apply]
    split
    · exact Units.continuous_val.comp ((GeneralLinear.determinantContinuous (R := R) (n := r)).continuous.zpow _)
    · exact continuous_const

end Embedding

/-- The cross terms among the appended coordinates contribute this integer exponent. -/
def paddingCrossExponent {s : ℕ} (t : Fin s → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then t i * t j else 0

/-- The parameter for the padded embedding when the appended exponents sum to `−1`. -/
def paddingExponent {s : ℕ} (t : Fin s → ℤ) : ℤ :=
  -1 + paddingCrossExponent t

/-- Appending one exponent adds its product with the sum of the previous exponents. -/
theorem paddingCrossExponent_snoc {s : ℕ} (t : Fin s → ℤ) (a : ℤ) :
    paddingCrossExponent (Fin.snoc t a) = paddingCrossExponent t + (∑ i, t i) * a := by
  have h (i : Fin s) : ¬ Fin.last s < i.castSucc := not_lt_of_ge (Fin.le_last _)
  simp only [paddingCrossExponent, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte, h, lt_self_iff_false,
    Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Finset.sum_mul]

private theorem exists_paddingExponent_eq_neg_succ (k : ℕ) :
    ∃ s > 0, ∃ t : Fin s → ℤ, (∑ i, t i) = -1 ∧ paddingExponent t = -((k : ℤ) + 1) := by
  induction k with
  | zero => exact ⟨1, Nat.zero_lt_one, fun _ => -1, by simp, by simp [paddingExponent, paddingCrossExponent]⟩
  | succ k ih =>
    obtain ⟨s, hs, t, ht, hk⟩ := ih
    refine ⟨s + 2, by omega, Fin.snoc (Fin.snoc t 1) (-1), ?_, ?_⟩
    · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ht]
      norm_num
    · unfold paddingExponent at hk ⊢
      rw [paddingCrossExponent_snoc, paddingCrossExponent_snoc]
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ht, Nat.cast_succ]
      linarith

/-- Every twisting parameter modulo `n` is realized by some padding. -/
theorem exists_paddingExponent_modEq (n : ℕ) (hn : 0 < n) (c : ℤ) :
    ∃ s > 0, ∃ t : Fin s → ℤ, (∑ i, t i) = -1 ∧ paddingExponent t ≡ c [ZMOD (n : ℤ)] := by
  let d := (-c - 1) % (n : ℤ)
  have hd : 0 ≤ d := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  obtain ⟨s, hs, t, ht, he⟩ := exists_paddingExponent_eq_neg_succ d.toNat
  refine ⟨s, hs, t, ht, Int.modEq_iff_dvd.mpr ?_⟩
  rw [he, Int.toNat_of_nonneg hd]
  refine ⟨-((-c - 1) / (n : ℤ)), ?_⟩
  have h := Int.emod_add_mul_ediv (-c - 1) (n : ℤ)
  change d + (n : ℤ) * ((-c - 1) / (n : ℤ)) = -c - 1 at h
  linarith

end Langlands.KazhdanPatterson
