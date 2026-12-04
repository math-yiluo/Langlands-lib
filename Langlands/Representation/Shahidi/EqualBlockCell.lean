import Langlands.Representation.Shahidi.Geometry
import Langlands.Representation.Shahidi.OpenCellGeometry
import Langlands.Representation.Shahidi.TwoBlocks
import Langlands.Group.GL.OppositeBlocks

/-! # Signed Weyl representative and conjugation in two equal blocks -/

namespace Langlands.Shahidi

open GeneralLinear Matrix

universe u

variable {R : Type u} [CommRing R] {r : ℕ}

private def equalBlockCoordinates (r : ℕ) (R : Type u) [CommRing R] :
    Langlands.GeneralLinear (r + r) R →* Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R :=
  (Matrix.reindexRingEquiv R finSumFinEquiv.symm).toMonoidHom.comp (Units.coeHom _)

private theorem equalBlockCoordinates_injective :
    Function.Injective (equalBlockCoordinates r R) :=
  (Matrix.reindexRingEquiv R finSumFinEquiv.symm).injective.comp Units.val_injective

private theorem equalBlockCoordinates_apply (g : Langlands.GeneralLinear (r + r) R)
    (i j : Fin r ⊕ Fin r) :
    equalBlockCoordinates r R g i j = g (finSumFinEquiv i) (finSumFinEquiv j) := rfl

private theorem equalBlockCoordinates_upper (X : Matrix (Fin r) (Fin r) R) :
    equalBlockCoordinates r R (upper r r R X) = fromBlocks 1 X 0 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [equalBlockCoordinates_apply, -Fin.natAdd_eq_addNat, Matrix.one_apply]

private theorem equalBlockCoordinates_lower (X : Matrix (Fin r) (Fin r) R) :
    equalBlockCoordinates r R (lower r r R X) = fromBlocks 1 0 X 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [equalBlockCoordinates_apply, -Fin.natAdd_eq_addNat, Matrix.one_apply]

private theorem equalBlockCoordinates_blockSum (a b : Langlands.GeneralLinear r R) :
    equalBlockCoordinates r R (blockSum (a, b)) = fromBlocks a.val 0 0 b.val := by
  ext i j
  cases i <;> cases j <;>
    simp [equalBlockCoordinates_apply, -Fin.natAdd_eq_addNat]

/-- The signed swap with block rows `(0, −1)` and `(1, 0)`. -/
def signedBlockWeyl (r : ℕ) (R : Type u) [CommRing R] : Langlands.GeneralLinear (r + r) R :=
  upper r r R (-1) * lower r r R 1 * upper r r R (-1)

private theorem equalBlockCoordinates_signedBlockWeyl :
    equalBlockCoordinates r R (signedBlockWeyl r R) = fromBlocks 0 (-1) 1 0 := by
  simp only [signedBlockWeyl, map_mul, equalBlockCoordinates_upper, equalBlockCoordinates_lower,
    fromBlocks_multiply]
  simp

private theorem equalBlockCoordinates_blockWeyl :
    equalBlockCoordinates r R (blockWeyl r r R) = fromBlocks 0 1 1 0 := by
  ext i j
  change (blockWeyl r r R) (finSumFinEquiv i) (finSumFinEquiv j) = _
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [-Fin.natAdd_eq_addNat] using blockWeyl_top_left r r R i j
    | inr j => simpa [-Fin.natAdd_eq_addNat, Matrix.one_apply] using blockWeyl_top_right r r R i j
  | inr i =>
    cases j with
    | inl j => simpa [-Fin.natAdd_eq_addNat, Matrix.one_apply] using blockWeyl_bottom_left r r R i j
    | inr j => simpa [-Fin.natAdd_eq_addNat] using blockWeyl_bottom_right r r R i j

/-- The signed swap differs from the permutation swap by the first scalar sign. -/
theorem signedBlockWeyl_eq_sign_mul_blockWeyl :
    signedBlockWeyl r R = blockSum (GeneralLinear.scalar (n := r) (-1 : Rˣ), 1) * blockWeyl r r R := by
  apply equalBlockCoordinates_injective
  have hscalar : (GeneralLinear.scalar (n := r) (-1 : Rˣ)).val = (-1 : Matrix (Fin r) (Fin r) R) := by
    change Matrix.diagonal (fun _ => (-1 : R)) = _
    ext i j
    by_cases h : i = j <;> simp [h]
  simp [equalBlockCoordinates_signedBlockWeyl, equalBlockCoordinates_blockSum,
    equalBlockCoordinates_blockWeyl, fromBlocks_multiply, hscalar]

/-- The signed swap interchanges the diagonal blocks by conjugation. -/
theorem signedBlockWeyl_conjugate_blockSum (a b : Langlands.GeneralLinear r R) :
    signedBlockWeyl r R * blockSum (a, b) * (signedBlockWeyl r R)⁻¹ = blockSum (b, a) := by
  let w := signedBlockWeyl r R
  apply mul_left_injective w
  change w * blockSum (a, b) * w⁻¹ * w = blockSum (b, a) * w
  rw [inv_mul_cancel_right]
  dsimp only [w]
  apply equalBlockCoordinates_injective
  simp [equalBlockCoordinates_signedBlockWeyl, equalBlockCoordinates_blockSum,
    fromBlocks_multiply]

/-- In the translated upper chart, the bottom-right block is the matrix parameter. -/
theorem signedBlockWeyl_mul_upper_botRight (X : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (signedBlockWeyl r R * upper r r R X) (i.natAdd r) (j.natAdd r) = X i j := by
  have h := congrArg (fun M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R =>
    M (Sum.inr i) (Sum.inr j))
    (show equalBlockCoordinates r R (signedBlockWeyl r R * upper r r R X) =
        fromBlocks 0 (-1) 1 X by
      simp [equalBlockCoordinates_signedBlockWeyl, equalBlockCoordinates_upper,
        fromBlocks_multiply])
  simpa [equalBlockCoordinates_apply, -Fin.natAdd_eq_addNat] using h

/-- Diagonal conjugation acts on the upper block by left and inverse right multiplication. -/
theorem blockSum_conjugate_upper (a b : Langlands.GeneralLinear r R)
    (X : Matrix (Fin r) (Fin r) R) :
    blockSum (a, b) * upper r r R X * (blockSum (a, b))⁻¹ =
      upper r r R (a.val * X * (b⁻¹).val) := by
  let d := blockSum (a, b)
  apply mul_left_injective d
  change d * upper r r R X * d⁻¹ * d = upper r r R (a.val * X * (b⁻¹).val) * d
  rw [inv_mul_cancel_right]
  dsimp only [d]
  apply equalBlockCoordinates_injective
  simp [equalBlockCoordinates_upper, equalBlockCoordinates_blockSum,
    fromBlocks_multiply, Matrix.mul_assoc]

/-- Diagonal conjugation acts on the lower block by left and inverse right multiplication. -/
theorem blockSum_conjugate_lower (a b : Langlands.GeneralLinear r R)
    (X : Matrix (Fin r) (Fin r) R) :
    blockSum (a, b) * lower r r R X * (blockSum (a, b))⁻¹ =
      lower r r R (b.val * X * (a⁻¹).val) := by
  let d := blockSum (a, b)
  apply mul_left_injective d
  change d * lower r r R X * d⁻¹ * d = lower r r R (b.val * X * (a⁻¹).val) * d
  rw [inv_mul_cancel_right]
  dsimp only [d]
  apply equalBlockCoordinates_injective
  simp [equalBlockCoordinates_lower, equalBlockCoordinates_blockSum,
    fromBlocks_multiply, Matrix.mul_assoc]

variable (hr : 0 < r)

/-- Upper matrix coordinates take values in the actual two-block radical. -/
theorem upper_mem_twoBlocks_unipotent (X : Matrix (Fin r) (Fin r) R) :
    upper r r R X ∈ (twoBlocks r r hr hr).unipotentSubgroup R := by
  rw [BlockShape.mem_unipotentSubgroup_iff, twoBlocks_mem_parabolic_iff]
  refine ⟨upper_second_first r r R X, ?_⟩
  intro i
  fin_cases i
  · intro a b
    exact (congrArg₂ (upper r r R X).val (twoBlocks_index_first hr hr a)
      (twoBlocks_index_first hr hr b)).trans (upper_first_first r r R X a b)
  · intro a b
    exact (congrArg₂ (upper r r R X).val (twoBlocks_index_second hr hr a)
      (twoBlocks_index_second hr hr b)).trans (upper_second_second r r R X a b)

/-- Lower matrix coordinates take values in the actual opposite radical. -/
theorem lower_mem_twoBlocks_oppositeUnipotent (X : Matrix (Fin r) (Fin r) R) :
    lower r r R X ∈ (twoBlocks r r hr hr).oppositeUnipotentSubgroup R := by
  rw [BlockShape.mem_oppositeUnipotentSubgroup_iff, BlockShape.mem_oppositeParabolic_iff]
  constructor
  · intro i j a b h
    fin_cases i <;> fin_cases j
    · exact False.elim ((lt_irrefl _) h)
    · exact (congrArg₂ (lower r r R X).val (twoBlocks_index_first hr hr a)
        (twoBlocks_index_second hr hr b)).trans (lower_first_second r r R X a b)
    · exact False.elim (by simp at h)
    · exact False.elim ((lt_irrefl _) h)
  · intro i
    fin_cases i
    · intro a b
      exact (congrArg₂ (lower r r R X).val (twoBlocks_index_first hr hr a)
        (twoBlocks_index_first hr hr b)).trans (lower_first_first r r R X a b)
    · intro a b
      exact (congrArg₂ (lower r r R X).val (twoBlocks_index_second hr hr a)
        (twoBlocks_index_second hr hr b)).trans (lower_second_second r r R X a b)

/-- Every element of the upper radical has the displayed upper block coordinates. -/
theorem exists_upper_eq_of_mem_twoBlocks_unipotent (g : Langlands.GeneralLinear (r + r) R)
    (hg : g ∈ (twoBlocks r r hr hr).unipotentSubgroup R) :
    ∃ X : Matrix (Fin r) (Fin r) R, upper r r R X = g := by
  let X : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => g (i.castAdd r) (j.natAdd r)
  obtain ⟨hP, hdiag⟩ := ((twoBlocks r r hr hr).mem_unipotentSubgroup_iff R g).mp hg
  refine ⟨X, Units.ext ?_⟩
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [show (upper r r R X).val (i.castAdd r) (j.castAdd r) = _ from upper_first_first _ _ _ _ _ _]
      exact (hdiag 0 i j).symm.trans (congrArg₂ g.val (twoBlocks_index_first hr hr i)
        (twoBlocks_index_first hr hr j))
    | right j => exact upper_first_second _ _ _ _ _ _
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [show (upper r r R X).val (i.natAdd r) (j.castAdd r) = _ from upper_second_first _ _ _ _ _ _]
      exact ((twoBlocks_mem_parabolic_iff hr hr R g).mp hP i j).symm
    | right j =>
      rw [show (upper r r R X).val (i.natAdd r) (j.natAdd r) = _ from upper_second_second _ _ _ _ _ _]
      exact (hdiag 1 i j).symm.trans (congrArg₂ g.val (twoBlocks_index_second hr hr i)
        (twoBlocks_index_second hr hr j))

/-- Lower coordinates add under multiplication. -/
theorem lower_add (m n : ℕ) (R : Type u) [CommRing R]
    (X Y : Matrix (Fin n) (Fin m) R) : lower m n R (X + Y) = lower m n R X * lower m n R Y :=
  OpenCell.lower_add X Y

@[simp]
theorem lower_zero (m n : ℕ) (R : Type u) [CommRing R] :
    lower m n R 0 = 1 := by simp [lower]

@[simp]
theorem lower_neg (m n : ℕ) (R : Type u) [CommRing R] (X : Matrix (Fin n) (Fin m) R) :
    lower m n R (-X) = (lower m n R X)⁻¹ :=
  (OpenCell.lower_inv X).symm

/-- Every element of the opposite radical has the displayed lower block coordinates. -/
theorem exists_lower_eq_of_mem_twoBlocks_oppositeUnipotent
    (g : Langlands.GeneralLinear (r + r) R)
    (hg : g ∈ (twoBlocks r r hr hr).oppositeUnipotentSubgroup R) :
    ∃ X : Matrix (Fin r) (Fin r) R, lower r r R X = g := by
  let X : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => g (i.natAdd r) (j.castAdd r)
  obtain ⟨hP, hdiag⟩ := ((twoBlocks r r hr hr).mem_oppositeUnipotentSubgroup_iff R g).mp hg
  refine ⟨X, Units.ext ?_⟩
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [show (lower r r R X).val (i.castAdd r) (j.castAdd r) = _ from lower_first_first _ _ _ _ _ _]
      exact (hdiag 0 i j).symm.trans (congrArg₂ g.val (twoBlocks_index_first hr hr i)
        (twoBlocks_index_first hr hr j))
    | right j =>
      rw [show (lower r r R X).val (i.castAdd r) (j.natAdd r) = _ from lower_first_second _ _ _ _ _ _]
      have h := ((twoBlocks r r hr hr).mem_oppositeParabolic_iff R g).mp hP 0 1 i j
        (show (0 : Fin 2) < 1 by decide)
      exact h.symm.trans (congrArg₂ g.val (twoBlocks_index_first hr hr i)
        (twoBlocks_index_second hr hr j))
  | right i =>
    induction j using Fin.addCases with
    | left j => exact lower_second_first _ _ _ _ _ _
    | right j =>
      rw [show (lower r r R X).val (i.natAdd r) (j.natAdd r) = _ from lower_second_second _ _ _ _ _ _]
      exact (hdiag 1 i j).symm.trans (congrArg₂ g.val (twoBlocks_index_second hr hr i)
        (twoBlocks_index_second hr hr j))

/-- If the translated upper coordinate lies in the product of the standard
parabolic and the opposite radical, its parameter is an invertible matrix. -/
theorem exists_gl_of_signedBlockWeyl_mul_upper_eq_parabolic_mul_lower
    (X Y : Matrix (Fin r) (Fin r) R) (p : (twoBlocks r r hr hr).parabolic R)
    (h : signedBlockWeyl r R * upper r r R X = p.val * lower r r R Y) :
    ∃ x : Langlands.GeneralLinear r R, x.val = X := by
  refine ⟨(twoBlocks r r hr hr).leviProjection R p 1, ?_⟩
  ext i j
  have he : (p.val * lower r r R Y) (i.natAdd r) (j.natAdd r) =
      p.val (i.natAdd r) (j.natAdd r) := by
    change (p.val.val * (lower r r R Y).val) (i.natAdd r) (j.natAdd r) = _
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp [-Fin.natAdd_eq_addNat, mul_ite]
  exact (twoBlocks_leviProjection_second hr hr R p i j).trans (he.symm.trans
    ((congrArg (fun g : Langlands.GeneralLinear (r + r) R =>
      g.val (i.natAdd r) (j.natAdd r)) h).symm.trans (signedBlockWeyl_mul_upper_botRight X i j)))

end Langlands.Shahidi
