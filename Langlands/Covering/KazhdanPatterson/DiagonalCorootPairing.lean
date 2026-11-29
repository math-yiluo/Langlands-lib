import Langlands.Covering.KazhdanPatterson.CorootCoordinates
import Langlands.Covering.KazhdanPatterson.CorootProducts
import Langlands.Covering.KazhdanPatterson.Pullback
import Langlands.Covering.KazhdanPatterson.Torus

/-! # The determinant embedding on diagonals and its coroot pairing -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open scoped BigOperators

variable {r : ℕ} {U A : Type*} [CommGroup U] [CommGroup A]

/-- Append the inverse of the product of the diagonal entries. -/
def determinantOneDiagonalEmbedding : (Fin r → U) →* detOneDiagonal r U where
  toFun t := ⟨Fin.snoc t (diagonalDeterminant t)⁻¹, by
    rw [mem_detOneDiagonal, Fin.prod_univ_castSucc]
    simp [diagonalDeterminant_apply]⟩
  map_one' := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_mul' t s := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Finset.prod_mul_distrib, mul_comm]
    · simp

@[simp]
theorem determinantOneDiagonalEmbedding_apply (t : Fin r → U) :
    (determinantOneDiagonalEmbedding t).val = Fin.snoc t (diagonalDeterminant t)⁻¹ :=
  rfl

private theorem partialProd_snoc_castSucc (t : Fin r → U) (a : U) (i : Fin (r + 1)) :
    Fin.partialProd (Fin.snoc t a) i.castSucc = Fin.partialProd t i := by
  refine Fin.inductionOn i (by simp) (fun j ih => ?_)
  rw [Fin.castSucc_succ, Fin.partialProd_succ, Fin.partialProd_succ, Fin.snoc_castSucc, ih]

theorem simpleCorootCoordinates_determinantOneDiagonalEmbedding (t : Fin r → U) (i : Fin r) :
    simpleCorootCoordinates r U (determinantOneDiagonalEmbedding t) i =
      Fin.partialProd t i.succ := by
  change Fin.partialProd (Fin.snoc t (diagonalDeterminant t)⁻¹) i.castSucc.succ =
      Fin.partialProd t i.succ
  rw [← Fin.castSucc_succ, partialProd_snoc_castSucc]

/-- The determinant embedding takes a diagonal matrix to the appended unit tuple. -/
theorem determinantEmbedding_diagonalUnits {F : Type*} [Field F] (t : Fin r → Fˣ) :
    determinantEmbedding (diagonalUnits t) =
      slDiagonalMatrix r F (determinantOneDiagonalEmbedding t) := by
  apply Subtype.ext
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · change determinantEmbedding (diagonalUnits t) (Fin.last r) (Fin.last r) =
        Matrix.diagonal (fun k => ((determinantOneDiagonalEmbedding t).val k : F))
          (Fin.last r) (Fin.last r)
      rw [determinantEmbedding_last, determinant_diagonalUnits, Matrix.diagonal_apply_eq,
        determinantOneDiagonalEmbedding_apply, Fin.snoc_last]
    · change (Matrix.fromBlocks (diagonalUnits t).val 0 0
        (Matrix.scalar (Fin 1) ((GeneralLinear.determinant (diagonalUnits t))⁻¹).val)).reindex
          finSumFinEquiv finSumFinEquiv (Fin.last r) j'.castSucc =
        Matrix.diagonal (fun k => ((determinantOneDiagonalEmbedding t).val k : F))
          (Fin.last r) j'.castSucc
      simp [Matrix.reindex_apply, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j').symm]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · change (Matrix.fromBlocks (diagonalUnits t).val 0 0
        (Matrix.scalar (Fin 1) ((GeneralLinear.determinant (diagonalUnits t))⁻¹).val)).reindex
          finSumFinEquiv finSumFinEquiv i'.castSucc (Fin.last r) =
        Matrix.diagonal (fun k => ((determinantOneDiagonalEmbedding t).val k : F))
          i'.castSucc (Fin.last r)
      simp [Matrix.reindex_apply]
    · change determinantEmbedding (diagonalUnits t) i'.castSucc j'.castSucc =
        Matrix.diagonal (fun k => ((determinantOneDiagonalEmbedding t).val k : F))
          i'.castSucc j'.castSucc
      rw [determinantEmbedding_castSucc]
      simp [diagonalUnits, Matrix.diagonal_apply, Fin.castSucc_inj]

private theorem partialProd_end (t : Fin r → U) :
    Fin.partialProd t (Fin.last r) = diagonalDeterminant t := by
  rw [Fin.partialProd]
  simp [List.take_of_length_le, Fin.prod_ofFn, diagonalDeterminant_apply]

private theorem prefixPairProduct (b : U →* U →* A) (t s : Fin r → U) :
    (∏ j, (b (Fin.partialProd t j.castSucc) (s j))⁻¹) =
      ∏ ij ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2),
        (b (t ij.1) (s ij.2))⁻¹ := by
  rw [Finset.prod_filter, Fintype.prod_prod_type_right]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fin.partialProd, List.prod_take_ofFn, map_prod, MonoidHom.finsetProd_apply,
    ← Finset.prod_inv_distrib, Finset.prod_filter]
  rfl

/-- The neighboring factors telescope to the inverse symbol over all `i < j`,
together with the endpoint determinant factor. -/
theorem corootProductFactor_diagonal (b : U →* U →* A) (t s : Fin r → U) :
    corootProductFactor (fun x y => b x y) (fun i => Fin.partialProd t i.succ)
        (fun i => Fin.partialProd s i.succ) =
      b (diagonalDeterminant t) (diagonalDeterminant s) *
        ∏ ij ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2),
          (b (t ij.1) (s ij.2))⁻¹ := by
  rw [← prefixPairProduct]
  cases r with
  | zero => simp [corootProductFactor]
  | succ r =>
    rw [corootProductFactor, Fin.prod_univ_castSucc]
    have hn : ¬ (Fin.last r : ℕ) + 1 < r + 1 := by simp
    simp only [dite_eq_right hn, mul_one, Fin.succ_last, partialProd_end]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.partialProd_zero, map_one, MonoidHom.one_apply,
      inv_one, one_mul]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hi : (i.castSucc : ℕ) + 1 < r + 1 := Nat.succ_lt_succ i.isLt
    rw [dite_eq_left hi, show (⟨(i.castSucc : ℕ) + 1, hi⟩ : Fin (r + 1)) = i.succ from rfl,
      Fin.partialProd_succ s i.succ, Fin.castSucc_succ, map_mul]
    simp

/-- The inverse Hilbert-symbol convention gives the raw pullback parameter `-1`. -/
theorem corootProductFactor_inverseSymbol (H : U →* U →* A) (t s : Fin r → U) :
    corootProductFactor (fun x y => (H⁻¹) x y) (fun i => Fin.partialProd t i.succ)
      (fun i => Fin.partialProd s i.succ) = torusPairing H (-1) t s := by
  rw [corootProductFactor_diagonal, torusPairing_apply]
  simp [mul_comm]

end Langlands.KazhdanPatterson
