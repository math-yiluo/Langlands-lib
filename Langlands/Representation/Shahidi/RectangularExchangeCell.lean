import Langlands.Representation.Shahidi.OpenCellThreeBlockCoordinates
import Langlands.Representation.Shahidi.TwoBlocks

/-! # The rectangular exchange in lower-cell coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Matrix

universe u

variable {R : Type u}

/-- Join successive rectangular blocks along the columns. -/
def exchangeJoinColumns {r c t : ℕ} (X : Matrix (Fin r) (Fin c) R)
    (B : Matrix (Fin r) (Fin t) R) : Matrix (Fin r) (Fin (c + t)) R :=
  Matrix.of fun i j => Sum.elim (X i) (B i) (finSumFinEquiv.symm j)

/-- Join successive rectangular blocks along the rows. -/
def exchangeJoinRows {r c t : ℕ} (Y : Matrix (Fin c) (Fin r) R)
    (H : Matrix (Fin t) (Fin r) R) : Matrix (Fin (c + t)) (Fin r) R :=
  Matrix.of fun i => Sum.elim Y H (finSumFinEquiv.symm i)

@[simp] theorem exchangeJoinColumns_left {r c t : ℕ}
    (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin t) R)
    (i : Fin r) (j : Fin c) : exchangeJoinColumns X B i (j.castAdd t) = X i j := by
  simp [exchangeJoinColumns, -Fin.natAdd_eq_addNat]

@[simp] theorem exchangeJoinColumns_right {r c t : ℕ}
    (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin t) R)
    (i : Fin r) (j : Fin t) : exchangeJoinColumns X B i (j.natAdd c) = B i j := by
  simp [exchangeJoinColumns, -Fin.natAdd_eq_addNat]

@[simp] theorem exchangeJoinRows_left {r c t : ℕ}
    (Y : Matrix (Fin c) (Fin r) R) (H : Matrix (Fin t) (Fin r) R)
    (i : Fin c) (j : Fin r) : exchangeJoinRows Y H (i.castAdd t) j = Y i j := by
  simp [exchangeJoinRows, -Fin.natAdd_eq_addNat]
  rfl

@[simp] theorem exchangeJoinRows_right {r c t : ℕ}
    (Y : Matrix (Fin c) (Fin r) R) (H : Matrix (Fin t) (Fin r) R)
    (i : Fin t) (j : Fin r) : exchangeJoinRows Y H (i.natAdd c) j = H i j := by
  simp [exchangeJoinRows, -Fin.natAdd_eq_addNat]
  rfl

variable [CommRing R]

/-- Matrix coordinates with a sum as index type for the two blocks. -/
private def coordinates (r b : ℕ) (R : Type u) [CommRing R] :
    GeneralLinear (r + b) R →* Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin b) R :=
  (Matrix.reindexRingEquiv R finSumFinEquiv.symm).toMonoidHom.comp (Units.coeHom _)

private theorem coordinates_injective (r b : ℕ) : Function.Injective (coordinates r b R) :=
  (Matrix.reindexRingEquiv R finSumFinEquiv.symm).injective.comp Units.val_injective

private theorem coordinates_apply {r b : ℕ} (g : GeneralLinear (r + b) R)
    (i j : Fin r ⊕ Fin b) : coordinates r b R g i j = g (finSumFinEquiv i) (finSumFinEquiv j) := rfl

private theorem coordinates_upper {r b : ℕ} (X : Matrix (Fin r) (Fin b) R) :
    coordinates r b R (upper r b R X) = fromBlocks 1 X 0 1 := by
  ext i j
  cases i <;> cases j <;> simp [coordinates_apply, -Fin.natAdd_eq_addNat, Matrix.one_apply]

private theorem coordinates_lower {r b : ℕ} (Y : Matrix (Fin b) (Fin r) R) :
    coordinates r b R (lower r b R Y) = fromBlocks 1 0 Y 1 := by
  ext i j
  cases i <;> cases j <;> simp [coordinates_apply, -Fin.natAdd_eq_addNat, Matrix.one_apply]

private theorem coordinates_blockSum {r b : ℕ} (a : GeneralLinear r R) (d : GeneralLinear b R) :
    coordinates r b R (blockSum (a, d)) = fromBlocks a.val 0 0 d.val := by
  ext i j
  cases i <;> cases j <;> simp [coordinates_apply, -Fin.natAdd_eq_addNat]

private theorem exchangeJoinRows_mul_exchangeJoinColumns {r c t : ℕ}
    (Y : Matrix (Fin c) (Fin r) R) (H : Matrix (Fin t) (Fin r) R)
    (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin t) R) :
    exchangeJoinRows Y H * exchangeJoinColumns X B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Y * X) (Y * B) (H * X) (H * B)) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Matrix.mul_apply, Matrix.reindex_apply, -Fin.natAdd_eq_addNat]

private theorem exchangeJoinColumns_mul_exchangeJoinRows {r c t : ℕ}
    (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin t) R)
    (Y : Matrix (Fin c) (Fin r) R) (H : Matrix (Fin t) (Fin r) R) :
    exchangeJoinColumns X B * exchangeJoinRows Y H = X * Y + B * H := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_add, -Fin.natAdd_eq_addNat]

private theorem fromBlocks_mul_joinRows {r c t : ℕ}
    (A : Matrix (Fin c) (Fin c) R) (B : Matrix (Fin c) (Fin t) R)
    (C : Matrix (Fin t) (Fin c) R) (D : Matrix (Fin t) (Fin t) R)
    (Y : Matrix (Fin c) (Fin r) R) (H : Matrix (Fin t) (Fin r) R) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D) * exchangeJoinRows Y H =
      exchangeJoinRows (A * Y + B * H) (C * Y + D * H) := by
  ext i j
  induction i using Fin.addCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.reindex_apply, -Fin.natAdd_eq_addNat]

variable {r c : ℕ}

local notation "bRank" => (c + r)
local notation "w" => blockWeyl r bRank R
local notation "w₀" => blockWeyl c r R

private theorem mul_weylInv_apply {m n : ℕ} (g : GeneralLinear (m + n) R)
    (i j : Fin (m + n)) : (g * (blockWeyl m n R)⁻¹) i j =
      g i ((blockWeylPermutation m n).symm j) := by
  rw [blockWeyl, permutation_inv, mul_permutation_entry]
  rfl

private theorem mul_one_blockWeylInv_first (g : GeneralLinear (r + bRank) R)
    (i : Fin (r + bRank)) (j : Fin r) :
    (g * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) i (j.castAdd bRank) = g i (j.castAdd bRank) := by
  rw [OpenCell.mul_apply_split]
  simp [OpenCell.one_apply_gl, mul_ite, -Fin.natAdd_eq_addNat]

private theorem mul_one_blockWeylInv_second (g : GeneralLinear (r + bRank) R)
    (i : Fin (r + bRank)) (j : Fin bRank) :
    (g * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) i (j.natAdd r) =
      g i (((blockWeylPermutation c r).symm j).natAdd r) := by
  have hw (k : Fin bRank) : w₀⁻¹ k j = if (blockWeylPermutation c r).symm j = k then 1 else 0 := by
    rw [blockWeyl, permutation_inv, permutation_entry]
    rfl
  rw [OpenCell.mul_apply_split]
  simp [hw, mul_ite, -Fin.natAdd_eq_addNat]

private theorem exchangeColumn_first (g : GeneralLinear (r + bRank) R)
    (i : Fin (r + bRank)) (j : Fin r) :
    (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) i (j.castAdd bRank) = g i ((j.natAdd c).natAdd r) := by
  rw [mul_one_blockWeylInv_first, mul_weylInv_apply]
  apply congrArg (g i)
  apply Fin.ext
  simp
  omega

private theorem exchangeColumn_middle (g : GeneralLinear (r + bRank) R)
    (i : Fin (r + bRank)) (j : Fin c) :
    (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) i ((j.castAdd r).natAdd r) =
      g i ((j.castAdd r).natAdd r) := by
  rw [mul_one_blockWeylInv_second, mul_weylInv_apply]
  apply congrArg (g i)
  apply Fin.ext
  simp [Nat.add_comm]

private theorem exchangeColumn_last (g : GeneralLinear (r + bRank) R)
    (i : Fin (r + bRank)) (j : Fin r) :
    (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) i ((j.natAdd c).natAdd r) =
      g i (j.castAdd bRank) := by
  rw [mul_one_blockWeylInv_second, mul_weylInv_apply]
  apply congrArg (g i)
  apply Fin.ext
  simp

private def exchangeSecondMatrix (Y : Matrix (Fin c) (Fin r) R)
    (H : Matrix (Fin r) (Fin r) R) (X : Matrix (Fin r) (Fin c) R) : Matrix (Fin bRank) (Fin bRank) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 + Y * X) Y (H * X) H)

private theorem exchange_coordinates
    (Y : Matrix (Fin c) (Fin r) R) (H : Matrix (Fin r) (Fin r) R)
    (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin r) R) :
    coordinates r bRank R (lower r bRank R (exchangeJoinRows Y H) * upper r bRank R (exchangeJoinColumns X B) *
      w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) =
      fromBlocks B (exchangeJoinColumns X 1) (exchangeJoinRows (Y * B) (1 + H * B))
        (exchangeSecondMatrix Y H X) := by
  let g := lower r bRank R (exchangeJoinRows Y H) * upper r bRank R (exchangeJoinColumns X B)
  have hg : coordinates r bRank R g = fromBlocks 1 (exchangeJoinColumns X B) (exchangeJoinRows Y H)
      (1 + Matrix.reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (Y * X) (Y * B) (H * X) (H * B))) := by
    simp [g, coordinates_lower, coordinates_upper, fromBlocks_multiply,
      exchangeJoinRows_mul_exchangeJoinColumns, add_comm]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) (i.castAdd bRank) (j.castAdd bRank) = _
      rw [exchangeColumn_first]
      change coordinates r bRank R g (Sum.inl i) (Sum.inr (j.natAdd c)) = _
      simp [hg, -Fin.natAdd_eq_addNat]
    | inr j =>
      induction j using Fin.addCases with
      | left j =>
        change (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) (i.castAdd bRank) ((j.castAdd r).natAdd r) = _
        rw [exchangeColumn_middle]
        change coordinates r bRank R g (Sum.inl i) (Sum.inr (j.castAdd r)) = _
        simp [hg]
      | right j =>
        change (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) (i.castAdd bRank) ((j.natAdd c).natAdd r) = _
        rw [exchangeColumn_last]
        change coordinates r bRank R g (Sum.inl i) (Sum.inl j) = _
        simp [hg, -Fin.natAdd_eq_addNat]
  | inr i =>
    cases j with
    | inl j =>
      change (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) (i.natAdd r) (j.castAdd bRank) = _
      rw [exchangeColumn_first]
      change coordinates r bRank R g (Sum.inr i) (Sum.inr (j.natAdd c)) = _
      induction i using Fin.addCases <;>
        simp [hg, Matrix.one_apply, Matrix.reindex_apply, -Fin.natAdd_eq_addNat]
      intro e
      exact ((OpenCell.castAdd_lt_natAdd _ _).ne e).elim
    | inr j =>
      induction j using Fin.addCases with
      | left j =>
        change (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) (i.natAdd r) ((j.castAdd r).natAdd r) = _
        rw [exchangeColumn_middle]
        change coordinates r bRank R g (Sum.inr i) (Sum.inr (j.castAdd r)) = _
        induction i using Fin.addCases <;>
          simp [hg, exchangeSecondMatrix, Matrix.one_apply, Matrix.reindex_apply, -Fin.natAdd_eq_addNat]
        intro e
        exact ((OpenCell.castAdd_lt_natAdd _ _).ne e.symm).elim
      | right j =>
        change (g * w⁻¹ * blockSum ((1 : GeneralLinear r R), w₀⁻¹)) (i.natAdd r) ((j.natAdd c).natAdd r) = _
        rw [exchangeColumn_last]
        change coordinates r bRank R g (Sum.inr i) (Sum.inl j) = _
        induction i using Fin.addCases <;>
          simp [hg, exchangeSecondMatrix, Matrix.reindex_apply, -Fin.natAdd_eq_addNat]

/-- The second diagonal block of the parabolic factor, before its final
internal block permutation. -/
def rectangularExchangeSecond (Y : Matrix (Fin c) (Fin r) R) (g : GeneralLinear r R)
    (X : Matrix (Fin r) (Fin c) R) : GeneralLinear bRank R :=
  upper c r R (Y * (g⁻¹).val) * blockSum ((1 : GeneralLinear c R), g) * lower c r R X

private theorem rectangularExchangeSecond_val (Y : Matrix (Fin c) (Fin r) R)
    (g : GeneralLinear r R) (X : Matrix (Fin r) (Fin c) R) :
    (rectangularExchangeSecond Y g X).val = exchangeSecondMatrix Y g.val X := by
  have h : coordinates c r R (rectangularExchangeSecond Y g X) =
      fromBlocks (1 + Y * X) Y (g.val * X) g.val := by
    simp [rectangularExchangeSecond, coordinates_upper, coordinates_lower, coordinates_blockSum,
      fromBlocks_multiply]
  apply (Matrix.reindexRingEquiv R finSumFinEquiv.symm).injective
  change coordinates c r R (rectangularExchangeSecond Y g X) = _
  rw [h]
  change _ = Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
    (exchangeSecondMatrix Y g.val X)
  ext i j
  simp [exchangeSecondMatrix, Matrix.reindex_apply]

/-- The affine lower coordinate, before applying the inverse internal
permutation of the second block. -/
def rectangularExchangeLower (Y : Matrix (Fin c) (Fin r) R) (g : GeneralLinear r R)
    (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin r) R) : Matrix (Fin bRank) (Fin r) R :=
  exchangeJoinRows (-(Y * (g⁻¹).val)) (B + (g⁻¹).val + X * Y * (g⁻¹).val)

private theorem rectangularExchangeLower_top (Y : Matrix (Fin c) (Fin r) R)
    (g : GeneralLinear r R) (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin r) R) :
    exchangeJoinColumns X 1 * rectangularExchangeLower Y g X B = B + (g⁻¹).val := by
  rw [rectangularExchangeLower, exchangeJoinColumns_mul_exchangeJoinRows, Matrix.one_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc]
  abel

private theorem rectangularExchangeLower_bottom (Y : Matrix (Fin c) (Fin r) R)
    (g : GeneralLinear r R) (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin r) R) :
    (rectangularExchangeSecond Y g X).val * rectangularExchangeLower Y g X B =
      exchangeJoinRows (Y * B) (1 + g.val * B) := by
  rw [rectangularExchangeSecond_val, rectangularExchangeLower, exchangeSecondMatrix,
    fromBlocks_mul_joinRows]
  congr 1
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
    rw [show g.val * (g⁻¹).val = 1 from g.val_inv]
    abel

private theorem scalar_negOne_mul_inv_val (g : GeneralLinear r R) :
    (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹).val = -(g⁻¹).val := by
  have h : (GeneralLinear.scalar (n := r) (-1 : Rˣ)).val = (-1 : Matrix (Fin r) (Fin r) R) := by
    change Matrix.diagonal (fun _ => (-1 : R)) = _
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [Units.val_mul, h, neg_mul, Matrix.one_mul]

/-- Rectangular lower-cell exchange with an invertible square pivot. The
first diagonal block is `-g⁻¹`, and the second is the upper, diagonal and
lower product followed by its internal block permutation. -/
theorem rectangularExchange_mul (Y : Matrix (Fin c) (Fin r) R) (g : GeneralLinear r R)
    (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin r) R) :
    let d := rectangularExchangeSecond Y g X
    lower r bRank R (exchangeJoinRows Y g.val) * upper r bRank R (exchangeJoinColumns X B) * w⁻¹ =
      upper r bRank R (exchangeJoinColumns X 1 * (d⁻¹).val) *
        blockSum (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹, d * w₀) *
        lower r bRank R ((w₀⁻¹).val * rectangularExchangeLower Y g X B) := by
  dsimp only
  let d := rectangularExchangeSecond Y g X
  let v := rectangularExchangeLower Y g X B
  let M := exchangeJoinColumns X (1 : Matrix (Fin r) (Fin r) R)
  apply mul_right_cancel (b := blockSum ((1 : GeneralLinear r R), w₀⁻¹))
  apply coordinates_injective r bRank
  rw [exchange_coordinates]
  change _ = coordinates r bRank R (upper r bRank R (M * (d⁻¹).val) *
    blockSum (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹, d * w₀) *
    lower r bRank R ((w₀⁻¹).val * v) * blockSum ((1 : GeneralLinear r R), w₀⁻¹))
  simp only [map_mul, coordinates_upper, coordinates_blockSum, coordinates_lower, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    Units.val_mul, Units.val_one]
  have hd : (d⁻¹).val * d.val = 1 := d.inv_val
  have hw : (w₀).val * (w₀⁻¹).val = 1 := (w₀).val_inv
  have h₁ : M * (d⁻¹).val * (d.val * (w₀).val) = M * (w₀).val := by
    rw [Matrix.mul_assoc M, ← Matrix.mul_assoc (d⁻¹).val, hd, Matrix.one_mul]
  have htop : M * v = B + (g⁻¹).val := rectangularExchangeLower_top Y g X B
  have hbottom : d.val * v = exchangeJoinRows (Y * B) (1 + g.val * B) :=
    rectangularExchangeLower_bottom Y g X B
  simp only [h₁, Matrix.mul_assoc, ← Matrix.mul_assoc (w₀).val, hw, Matrix.one_mul, Matrix.mul_one,
    htop, hbottom]
  have hsign : (GeneralLinear.scalar (n := r) (-1 : Rˣ)).val * (g⁻¹).val = -(g⁻¹).val :=
    scalar_negOne_mul_inv_val g
  rw [hsign, add_comm B, ← add_assoc, neg_add_cancel, zero_add]
  change _ = fromBlocks B (exchangeJoinColumns X 1) (exchangeJoinRows (Y * B) (1 + g.val * B))
    (rectangularExchangeSecond Y g X).val
  rw [rectangularExchangeSecond_val]

variable (hr : 0 < r)

local notation "hbRank" => Nat.add_pos_right c hr

local notation "D" => twoBlocks r bRank hr hbRank

private def rectangularUpperParabolic (U : Matrix (Fin r) (Fin bRank) R) : (D).parabolic R :=
  ⟨upper r bRank R U, (twoBlocks_mem_parabolic_iff hr hbRank R _).mpr (upper_second_first r bRank R U)⟩

private theorem rectangularUpperParabolic_levi (U : Matrix (Fin r) (Fin bRank) R) :
    (D).leviProjection R (rectangularUpperParabolic hr U) = 1 := by
  funext i
  fin_cases i
  · change (show GeneralLinear r R from (D).leviProjection R (rectangularUpperParabolic hr U) 0) = 1
    apply Units.ext
    ext x y
    rw [twoBlocks_leviProjection_first hr hbRank R]
    exact (upper_first_first r bRank R U x y).trans (Matrix.one_apply (i := x) (j := y)).symm
  · change (show GeneralLinear bRank R from (D).leviProjection R (rectangularUpperParabolic hr U) 1) = 1
    apply Units.ext
    ext x y
    rw [twoBlocks_leviProjection_second hr hbRank R]
    exact (upper_second_second r bRank R U x y).trans (Matrix.one_apply (i := x) (j := y)).symm

/-- The factor in the source parabolic supplied by the rectangular exchange. -/
def rectangularExchangeParabolic (Y : Matrix (Fin c) (Fin r) R)
    (g : GeneralLinear r R) (X : Matrix (Fin r) (Fin c) R) : (D).parabolic R :=
  let d := rectangularExchangeSecond Y g X
  rectangularUpperParabolic hr (exchangeJoinColumns X 1 * (d⁻¹).val) *
    (D).leviInParabolic R ((twoBlockLeviEquiv hr hbRank R).symm
      (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹, d * w₀))

theorem rectangularExchangeParabolic_levi (Y : Matrix (Fin c) (Fin r) R)
    (g : GeneralLinear r R) (X : Matrix (Fin r) (Fin c) R) :
    twoBlockLeviEquiv hr hbRank R ((D).leviProjection R (rectangularExchangeParabolic hr Y g X)) =
      (GeneralLinear.scalar (-1 : Rˣ) * g⁻¹, rectangularExchangeSecond Y g X * w₀) := by
  rw [rectangularExchangeParabolic, map_mul, rectangularUpperParabolic_levi, one_mul,
    BlockShape.leviProjection_section, MulEquiv.apply_symm_apply]

/-- The exchanged point has its displayed lower coordinate in the actual
source parabolic chart. -/
theorem rectangularExchange_mul_lower (Y : Matrix (Fin c) (Fin r) R)
    (g : GeneralLinear r R) (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin r) R) :
    w * intertwiningUnipotent r bRank R (exchangeJoinRows Y g.val) * w⁻¹ *
        upper r bRank R (exchangeJoinColumns X B) * w⁻¹ =
      (rectangularExchangeParabolic hr Y g X).val *
        lower r bRank R ((w₀⁻¹).val * rectangularExchangeLower Y g X B) := by
  change lower r bRank R (exchangeJoinRows Y g.val) * upper r bRank R (exchangeJoinColumns X B) * w⁻¹ = _
  rw [rectangularExchange_mul]
  simp only [rectangularExchangeParabolic, Subgroup.coe_mul, BlockShape.leviInParabolic_val,
    twoBlocks_leviEmbedding, twoBlockLeviEquiv_symm_first, twoBlockLeviEquiv_symm_second]
  rfl

private theorem exchangeSecondMatrix_det (Y : Matrix (Fin c) (Fin r) R)
    (H : Matrix (Fin r) (Fin r) R) (X : Matrix (Fin r) (Fin c) R) :
    (exchangeSecondMatrix Y H X).det = H.det := by
  have h : fromBlocks (1 + Y * X) Y (H * X) H = fromBlocks (1 : Matrix (Fin c) (Fin c) R) Y 0 H *
      fromBlocks (1 : Matrix (Fin c) (Fin c) R) 0 X 1 := by
    simp [fromBlocks_multiply]
  rw [exchangeSecondMatrix, Matrix.det_reindex_self, h, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- An exchanged point in the lower cell has an invertible pivot. -/
theorem exists_rectangularExchange_pivot (Y : Matrix (Fin c) (Fin r) R)
    (H : Matrix (Fin r) (Fin r) R) (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin r) R)
    (q : (D).parabolic R) (Z : Matrix (Fin bRank) (Fin r) R)
    (h : lower r bRank R (exchangeJoinRows Y H) * upper r bRank R (exchangeJoinColumns X B) * w⁻¹ =
      q.val * lower r bRank R Z) : ∃ g : GeneralLinear r R, g.val = H := by
  let d : GeneralLinear bRank R := (D).leviProjection R q 1
  have hnormal := exchange_coordinates Y H X B
  rw [h] at hnormal
  have hD : (d * w₀⁻¹).val = exchangeSecondMatrix Y H X := by
    ext i j
    have he := congrArg (fun M : Matrix (Fin r ⊕ Fin bRank) (Fin r ⊕ Fin bRank) R =>
      M (Sum.inr i) (Sum.inr j)) hnormal
    change coordinates r bRank R (q.val * lower r bRank R Z *
      blockSum ((1 : GeneralLinear r R), w₀⁻¹)) (Sum.inr i) (Sum.inr j) =
        exchangeSecondMatrix Y H X i j at he
    rw [← he]
    simp only [map_mul, coordinates_lower, coordinates_blockSum, Matrix.mul_apply,
      Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂, fromBlocks_apply₂₁,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    simp [Matrix.one_apply, mul_ite, coordinates_apply, -Fin.natAdd_eq_addNat]
    change (d.val * (w₀).val⁻¹) i j = _
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * (w₀).val⁻¹ k j)
      (twoBlocks_leviProjection_second hr hbRank R q i k)
  have hunit := (Matrix.isUnit_iff_isUnit_det (d * w₀⁻¹).val).mp (d * w₀⁻¹).isUnit
  rw [hD, exchangeSecondMatrix_det] at hunit
  exact (Matrix.isUnit_iff_isUnit_det H).mpr hunit

end Langlands.Shahidi
