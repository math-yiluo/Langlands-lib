import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationFrameDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedBlockTranslation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviWordReorder
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviPrincipalSeries

/-! # The translation coefficient for two real blocks -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear LeviTensor TranslationFrame
open scoped TensorProduct Matrix.Norms.Operator Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} {i j : Fin B.length}
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ
local notation "MatC" => Matrix (Fin N) (Fin N) ℂ

private def indexOrderEmbedding (B : BlockShape N) (i : Fin B.length) : Fin (B.size i) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (B.index i) (fun a b h => (indexEquiv_lt_iff i a b).mpr h)

/-- The ordered coordinates of two standard Levi blocks. -/
def translationBlockSplit (hij : i < j) : TranslationSplit N (B.size i) (B.size j) where
  left := indexOrderEmbedding B i
  right := indexOrderEmbedding B j
  sep := B.index_lt_index_of_block_lt hij

private theorem levi_cols (m : B.Levi ℝ) (i : Fin B.length) (x : Fin N) (y : Fin (B.size i))
    (h : complexMatrix (B.leviEmbedding ℝ m) x (B.index i y) ≠ 0) :
    ∃ z, B.index i z = x := by
  obtain ⟨⟨k,z⟩,rfl⟩ := B.indexEquiv.surjective x
  by_cases he : k = i
  · subst k; exact ⟨z,rfl⟩
  · apply False.elim ∘ h
    erw [complexMatrix_apply, B.leviEmbedding_apply_ne ℝ m z y he, Complex.ofReal_zero]

private theorem levi_rows (m : B.Levi ℝ) (i : Fin B.length) (x : Fin N) (y : Fin (B.size i))
    (h : complexMatrix (B.leviEmbedding ℝ m) (B.index i y) x ≠ 0) :
    ∃ z, B.index i z = x := by
  obtain ⟨⟨k,z⟩,rfl⟩ := B.indexEquiv.surjective x
  by_cases he : k = i
  · subst k; exact ⟨z,rfl⟩
  · apply False.elim ∘ h
    erw [complexMatrix_apply, B.leviEmbedding_apply_ne ℝ m y z (Ne.symm he), Complex.ofReal_zero]

private theorem levi_diag (m : B.Levi ℝ) (i : Fin B.length) :
    (complexMatrix (B.leviEmbedding ℝ m) : MatC).submatrix (B.index i) (B.index i) =
      (complexMatrix (m i) : Matrix (Fin (B.size i)) (Fin (B.size i)) ℂ) := by
  ext x y
  rw [Matrix.submatrix_apply, complexMatrix_apply, B.leviEmbedding_apply_same, complexMatrix_apply]

private theorem levi_restricts (hij : i < j) (m : B.Levi ℝ) :
    (translationBlockSplit hij).Restricts (complexMatrix (B.leviEmbedding ℝ m))
      (complexMatrix (m i)) (complexMatrix (m j)) := by
  unfold TranslationSplit.Restricts
  rw [complexMatrix_inv, complexMatrix_inv, complexMatrix_inv, ← map_inv]
  exact ⟨⟨levi_cols m i, levi_cols m j⟩, ⟨levi_rows m⁻¹ i, levi_rows m⁻¹ j⟩,
    levi_diag m i, levi_diag m j, levi_diag m⁻¹ i, levi_diag m⁻¹ j⟩

private theorem diagonalPart_eq (B : BlockShape N) (a : Mat) :
    realDiagonalPart B a = blockLieMatrix B (diagBlock B a) := by
  ext x y
  obtain ⟨⟨k,s⟩,rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨l,t⟩,rfl⟩ := B.indexEquiv.surjective y
  rw [blockLieMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change (if B.coordinateBlock (B.index k s) = B.coordinateBlock (B.index l t) then
    a (B.index k s) (B.index l t) else 0) = _
  rw [coordinateBlock_index, coordinateBlock_index]
  by_cases he : k = l
  · subst l; rw [ite_eq_left rfl, Matrix.blockDiagonal'_apply_eq]; rfl
  · rw [ite_eq_right he, Matrix.blockDiagonal'_apply_ne _ _ _ he]

private theorem diag_projector (B : BlockShape N) (k : Fin B.length) :
    diagBlock B (realFirstProjector B) k =
      Matrix.diagonal (fun _ => if k.val = 0 then (1 : ℝ) else 0) := by
  ext x y
  rw [diagBlock, Matrix.submatrix_apply, realFirstProjector]
  by_cases he : x = y
  · subst y; rw [Matrix.diagonal_apply_eq, coordinateBlock_index, Matrix.diagonal_apply_eq]
  · have hn : B.index k x ≠ B.index k y := (indexOrderEmbedding B k).injective.ne he
    rw [Matrix.diagonal_apply_ne _ hn, Matrix.diagonal_apply_ne _ he]

private theorem diagonalPart_projector (B : BlockShape N) :
    realDiagonalPart B (realFirstProjector B) = realFirstProjector B := by
  ext x y
  by_cases h : x = y
  · subst y; simp [realDiagonalPart]
  · simp [realDiagonalPart, realFirstProjector, Matrix.diagonal_apply_ne _ h]

variable (u : TranslationFrame N) (v : TranslationFrame (B.size i))
  (w : TranslationFrame (B.size j)) (p q m : ℕ)

private theorem frame_compact {n : ℕ} (a : TranslationFrame n) (r m : ℕ) (k : unitaryCompact ℝ n) :
    (a.pair r m).groupAction (realCompactMap n k) = a.action r m k.val := rfl

set_option maxRecDepth 8192 in
theorem realExteriorCoefficientEmbedding (hij : i < j) :
    RealTranslationCoefficientEmbedding (B := B) (p := i) (q := j)
      (v.pair p m) (w.pair q m) (u.pair (p+q) m) := by
  let d := translationBlockSplit hij
  let f := d.frameInclusion u v w p q m
  have hd (a : Mat) (x) : f (leviTensorSum (v.derivative p m (diagBlock B a i))
      (w.derivative q m (diagBlock B a j)) x) = u.derivative (p+q) m (realDiagonalPart B a) (f x) := by
    refine d.realTranslationFrameDerivative u v w p q m _ _ _ ?_ x
    intro t
    rw [diagonalPart_eq, expCurve_blockLieMatrix]
    exact levi_restricts hij (fun k => expCurve ℝ (diagBlock B a k) t)
  refine ⟨f, d.frameInclusion_injective u v w p q m, ?_, ?_, hd⟩
  · intro y
    have he := hd (realFirstProjector B) y
    rw [diagonalPart_projector, diag_projector, diag_projector] at he
    have hz {n : ℕ} (a : TranslationFrame n) (r : ℕ) (z : ℝ) :
        a.derivative r m (Matrix.diagonal (fun _ => z)) = 0 := LinearMap.ext (a.derivative_scalar r m z)
    rw [hz, hz] at he
    change u.derivative (p+q) m (realFirstProjector B) (f y) = 0
    simpa only [leviTensorSum, LinearMap.rTensor_zero, LinearMap.lTensor_zero, add_zero,
      LinearMap.zero_apply, map_zero] using he.symm
  · intro k y
    rw [frame_compact v p m, frame_compact w q m,
      show realCompactLeviMap B k = realCompactMap N (compactLeviInclusion B k) from rfl,
      frame_compact u (p+q) m]
    have hK := d.realTranslationFrame u v w p q m (B.leviEmbedding ℝ k.val)
      (k.val i) (k.val j) (levi_restricts hij k.val)
    exact hK y

variable (π π' : Blocks ℝ B) (s : Fin B.length → ℂ)

/-- Translation of the individual blocks suffices for occurrence in a tensor
of the normalized induction with the ambient exterior coefficient. -/
def RealExteriorBlockTranslationStatement : Prop :=
  B.length = 2 → i < j →
  RealBlockTensorEmbedding (π i) (π' i) (v.pair p m) →
  RealBlockTensorEmbedding (π j) (π' j) (w.pair q m) →
  (realInducedPairModule π' s).OccursAsSubquotient
    (realInducedTensorModule π s (u.pair (p+q) m))

theorem realExteriorBlockTranslation :
    RealExteriorBlockTranslationStatement (B := B) (i := i) (j := j) u v w p q m π π' s := by
  intro hB hij hi hj
  let _ : FiniteDimensional ℂ (u.pair (p+q) m).Space :=
    inferInstanceAs (FiniteDimensional ℂ (TranslationTensorIndex N (p+q) m → ℂ))
  exact realInducedBlockTranslation (p := i) (q := j) π π' s _ _ _ hB hij.ne
    (fun k => by omega) hi hj (realExteriorCoefficientEmbedding u v w p q m hij)

#check RealExteriorBlockTranslationStatement
end Langlands.NormalizedIntertwining.Archimedean
