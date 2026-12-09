import Langlands.Global.AdelicGLBlockSiegelBounds
import Langlands.Group.GL.UnipotentEntries
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof

/-! # Contraction of a maximal cut inside a block

In the matrix of a maximal cut, the entries joining different blocks belong to the unipotent
radical of the block parabolic. The entries remaining in a single block cross the chosen
adjacent gap. A positive diagonal therefore contracts the associated archimedean matrix
direction at the exponential rate of that gap.
-/

noncomputable section

set_option autoImplicit false

universe u

open NumberField Set Langlands.GeneralLinear Langlands.Geometric Langlands.Global
open scoped Classical Matrix.Norms.Operator NNReal

namespace Langlands.GeneralLinear

variable {a b r : ℕ} {R : Type u}

local notation "cutEquiv" h:max => (finSumFinEquiv.trans (finCongr h))

/-- Place the rectangular cut entries in the strictly upper right block of a square matrix. -/
def cutDirection [Zero R] (h : a + b = r) (X : Matrix (Fin a) (Fin b) R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.reindex (cutEquiv h) (cutEquiv h) (Matrix.fromBlocks 0 X 0 0)

theorem blockUnipotent_val_eq_one_add_cutDirection [CommRing R] (h : a + b = r)
    (X : Matrix (Fin a) (Fin b) R) : (blockUnipotent h X).val = 1 + cutDirection h X := by
  ext i j
  obtain ⟨i, rfl⟩ := (cutEquiv h).surjective i
  obtain ⟨j, rfl⟩ := (cutEquiv h).surjective j
  simp only [blockUnipotent_val, cutDirection, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.add_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  cases i <;> cases j <;> simp [Matrix.one_apply]

theorem cutDirection_smul {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    (h : a + b = r) (t : S) (X : Matrix (Fin a) (Fin b) R) :
    cutDirection h (t • X) = t • cutDirection h X := by
  ext i j
  obtain ⟨i, rfl⟩ := (cutEquiv h).surjective i
  obtain ⟨j, rfl⟩ := (cutEquiv h).surjective j
  simp only [cutDirection, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.smul_apply]
  cases i <;> cases j <;> simp

private theorem cutDirection_support [Zero R] (h : a + b = r)
    (X : Matrix (Fin a) (Fin b) R) {i j : Fin r} (hij : cutDirection h X i j ≠ 0) :
    ∃ (l : Fin a) (k : Fin b), (cutEquiv h) (Sum.inl l) = i ∧
      (cutEquiv h) (Sum.inr k) = j ∧ cutDirection h X i j = X l k ∧ X l k ≠ 0 := by
  obtain ⟨i, rfl⟩ := (cutEquiv h).surjective i
  obtain ⟨j, rfl⟩ := (cutEquiv h).surjective j
  cases i <;> cases j <;>
    simp only [cutDirection, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, ne_eq, not_true_eq_false] at hij
  rename_i l k
  refine ⟨l, k, rfl, rfl, ?_, hij⟩
  simp only [cutDirection, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₂]

private theorem cutEquiv_inl_lt (h : a + b = r) (l : Fin a) :
    (((cutEquiv h) (Sum.inl l) : Fin r) : ℕ) < a := by
  simp

private theorem cutEquiv_inr_le (h : a + b = r) (k : Fin b) :
    a ≤ (((cutEquiv h) (Sum.inr k) : Fin r) : ℕ) := by
  simp [finSumFinEquiv_apply_right]

/-- Keep the entries of a maximal cut whose row and column lie in the same block of `P`. -/
def sameBlockCut [Zero R] (P : BlockShape r) (h : a + b = r)
    (X : Matrix (Fin a) (Fin b) R) : Matrix (Fin a) (Fin b) R :=
  Matrix.of fun l k =>
    if blockIndex P ((cutEquiv h) (Sum.inl l)) = blockIndex P ((cutEquiv h) (Sum.inr k)) then
      X l k else 0

theorem continuous_sameBlockCut [Zero R] [TopologicalSpace R]
    (P : BlockShape r) (h : a + b = r) :
    Continuous (sameBlockCut (R := R) P h) := by
  refine continuous_matrix fun l k => ?_
  by_cases hlk : blockIndex P ((cutEquiv h) (Sum.inl l)) = blockIndex P ((cutEquiv h) (Sum.inr k))
  · simpa only [sameBlockCut, Matrix.of_apply, ite_eq_left hlk, id] using
      (continuous_id : Continuous (id : Matrix (Fin a) (Fin b) R → _)).matrix_elem l k
  · simpa only [sameBlockCut, Matrix.of_apply, ite_eq_right hlk] using
      (continuous_const : Continuous fun _ : Matrix (Fin a) (Fin b) R => (0 : R))

/-- The entries removed by `sameBlockCut` give an element of the block parabolic radical. -/
theorem blockUnipotent_sub_sameBlockCut_mem [CommRing R] (P : BlockShape r) (h : a + b = r)
    (X : Matrix (Fin a) (Fin b) R) :
    blockUnipotent h (X - sameBlockCut P h X) ∈ P.unipotentSubgroup R := by
  rw [P.mem_unipotentSubgroup_iff_sub_one_mem R R, blockUnipotent_val_eq_one_add_cutDirection,
    add_sub_cancel_left, P.mem_upperBlocks (S := R)]
  rintro ⟨i, l⟩ ⟨j, k⟩ hij
  change cutDirection h (X - sameBlockCut P h X) (P.index i l) (P.index j k) = 0
  by_contra hne
  obtain ⟨l', k', hl, hk, _, hentry⟩ := cutDirection_support h _ hne
  have hlk : P.index i l ≤ P.index j k := by
    rw [← hl, ← hk]
    exact ((cutEquiv_inl_lt h l').trans_le (cutEquiv_inr_le h k')).le
  have hle : i ≤ j := by simpa using blockIndex_monotone P hlk
  have heq : i = j := le_antisymm hle (not_lt.mp hij)
  have hblocks : blockIndex P ((cutEquiv h) (Sum.inl l')) =
      blockIndex P ((cutEquiv h) (Sum.inr k')) := by
    simpa only [hl, hk, blockIndex_index] using heq
  exact hentry (by simp only [Matrix.sub_apply, sameBlockCut, Matrix.of_apply,
    ite_eq_left hblocks, sub_self])

end Langlands.GeneralLinear

namespace Langlands.Global.PrimitiveAdelicHeight

variable {K : Type u} [Field K] [NumberField K] {r a b : ℕ}

local notation "M" => mixedEmbedding.mixedSpace K
/-- The finite projection of the positive diagonal is the identity. -/
theorem finite_positiveDiagonal (x : Fin r → ℝ) :
    AdelicGL.finite K r (positiveDiagonal K r (Multiplicative.ofAdd x)) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [AdelicGL.finite_apply]
  change (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
    (fun i => PositiveRealIdeles.full K (PositiveRealTorus.expUnit (x i))) i j).2 =
    (1 : Matrix (Fin r) (Fin r) (FiniteAdeles K)) i j
  rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rfl

/-- In mixed archimedean coordinates the positive diagonal has entries `exp (x i)`. -/
theorem mixed_positiveDiagonal_val (x : Fin r → ℝ) :
    (archimedeanGLCoordinates K r
      (AdelicGL.infinite K r (positiveDiagonal K r (Multiplicative.ofAdd x)))).val =
      Matrix.diagonal (fun i => algebraMap ℝ M (Real.exp (x i))) := by
  apply Matrix.ext
  intro i j
  rw [archimedeanGLCoordinates_apply, AdelicGL.infinite_apply]
  change (InfiniteAdeleRing.ringEquiv_mixedSpace K) ((GroupScheme.GeneralLinear.diagonalMatrixUnits
    (Adeles K) (fun i => PositiveRealIdeles.full K (PositiveRealTorus.expUnit (x i))) i j).1) = _
  rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    change (InfiniteAdeleRing.ringEquiv_mixedSpace K)
      (PositiveRealIdeles.infiniteRealEmbedding K (Real.exp (x i))) = _
    rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · apply Complex.ofReal_injective
      rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
      exact PositiveRealIdeles.extensionEmbedding_realEmbedding K w.1 (Real.exp (x i))
    · exact PositiveRealIdeles.extensionEmbedding_realEmbedding K w.1 (Real.exp (x i))
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
    exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace K)

private theorem norm_le_card_mul_of_entry_bound {Y : ArchimedeanMatrix K r} {B : ℝ}
    (hB : 0 ≤ B) (hY : ∀ i j, ‖Y i j‖ ≤ B) : ‖Y‖ ≤ r * B := by
  let C : ℝ≥0 := ⟨B, hB⟩
  have hsup : ((Finset.univ : Finset (Fin r)).sup fun i => ∑ j : Fin r, ‖Y i j‖₊) ≤
      (r : ℝ≥0) * C := by
    apply Finset.sup_le
    intro i _
    calc
      ∑ j : Fin r, ‖Y i j‖₊ ≤ ∑ _j : Fin r, C :=
        Finset.sum_le_sum fun j _ => hY i j
      _ = (r : ℝ≥0) * C := by simp
  have hC : (C : ℝ) = B := rfl
  simpa only [Matrix.linfty_opNorm_def, NNReal.coe_mul, NNReal.coe_natCast, hC] using
    (NNReal.coe_le_coe.mpr hsup : _)

/-- Conjugating the retained cut direction by the inverse positive diagonal contracts it at
the gap between the two block coordinates on either side of the cut. -/
theorem norm_positiveDiagonal_conj_sameBlockCut_le (P : BlockShape r)
    {x : Fin r → ℝ} {t : ℝ} (ht : 0 ≤ t) (hx : x ∈ blockSiegelChamber P t)
    (h : a + b = r) (i : Fin P.length) (j k : Fin (P.size i))
    (hj : (P.index i j).val + 1 = a) (hk : (P.index i k).val = a)
    (X : Matrix (Fin a) (Fin b) M) {B : ℝ} (hB : 0 ≤ B) (hX : ∀ l m, ‖X l m‖ ≤ B) :
    let d := archimedeanGLCoordinates K r
      (AdelicGL.infinite K r (positiveDiagonal K r (Multiplicative.ofAdd x)))
    ‖(d⁻¹).val * cutDirection h (sameBlockCut P h X) * d.val‖ ≤
      r * (B * (Real.exp (2 * r * t) * Real.exp (-(x (P.index i j) - x (P.index i k))))) := by
  dsimp only
  rw [← map_inv, ← map_inv, ← map_inv, ← ofAdd_neg,
    mixed_positiveDiagonal_val, mixed_positiveDiagonal_val]
  let Y := cutDirection h (sameBlockCut P h X)
  let C := Real.exp (2 * r * t) * Real.exp (-(x (P.index i j) - x (P.index i k)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply norm_le_card_mul_of_entry_bound (mul_nonneg hB hC)
  intro l m
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, ← map_mul, ← Real.exp_add]
  change ‖algebraMap ℝ M (Real.exp (-(x l) + x m)) * Y l m‖ ≤ B * C
  rw [← Algebra.smul_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
    show -(x l) + x m = x m - x l by ring]
  by_cases hY : Y l m = 0
  · rw [hY, norm_zero, mul_zero]
    exact mul_nonneg hB hC
  obtain ⟨l', m', hl, hm, hentry, hne⟩ := cutDirection_support h _ hY
  have hblocks : blockIndex P l = blockIndex P m := by
    by_contra hdiff
    exact hne (by simp only [sameBlockCut, Matrix.of_apply, hl, hm, ite_eq_right hdiff])
  have hlj : l ≤ P.index i j := by
    have hv := cutEquiv_inl_lt h l'
    rw [hl] at hv
    change l.val ≤ (P.index i j).val
    omega
  have hkm : P.index i k ≤ m := by
    have hv := cutEquiv_inr_le h m'
    rw [hm] at hv
    change (P.index i k).val ≤ m.val
    omega
  have hli : blockIndex P l = i := le_antisymm
    (by simpa using blockIndex_monotone P hlj)
    (by rw [hblocks]; simpa using blockIndex_monotone P hkm)
  have hmi : blockIndex P m = i := hblocks.symm.trans hli
  obtain ⟨l₀, hl₀⟩ := exists_index_of_blockIndex_eq P hli
  obtain ⟨m₀, hm₀⟩ := exists_index_of_blockIndex_eq P hmi
  have hcontraction : Real.exp (x m - x l) ≤ C := by
    rw [← hl₀, ← hm₀]
    exact exp_sub_le_of_blockSiegel_crossing P ht hx i l₀ j k m₀
      ((index_strictMono P i).le_iff_le.mp (hl₀.le.trans hlj))
      ((index_strictMono P i).le_iff_le.mp (hkm.trans hm₀.ge))
  have hnorm : ‖Y l m‖ ≤ B := by
    change ‖cutDirection h (sameBlockCut P h X) l m‖ ≤ B
    rw [hentry]
    simpa only [sameBlockCut, Matrix.of_apply, hl, hm, ite_eq_left hblocks] using hX l' m'
  exact (mul_le_mul hcontraction hnorm (norm_nonneg _) hC).trans_eq (mul_comm C B)

end Langlands.Global.PrimitiveAdelicHeight
