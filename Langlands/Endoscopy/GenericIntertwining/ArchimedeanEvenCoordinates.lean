import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenTits
import Langlands.Endoscopy.Classical.TitsEvenEpsilonProof

/-! # Splitting coordinates for the nonsplit real even orthogonal model -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.EvenLift

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks
open EvenOrthogonal.MatrixModel
open ClassicalTits.Even (epsilonMatrix epsilonMatrix_mul_wingBasis)
open scoped _root_.Matrix

variable (m : ℕ)

abbrev EvenGL (m : ℕ) (K : Type) [Field K] := GeneralLinear (SplitBC.size .sp (m+1)) K

/-- Change the normalization on the definite plane from the identity to twice the identity. -/
def scale (j : Coord m) : ℂˣ := if j = mid m ∨ j = mid' m then
  Units.mk0 (Real.sqrt 2 : ℂ) (by exact_mod_cast (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2)).ne')
  else 1

def scaling : EvenGL m ℂ := monomial 1 (scale m)

theorem scaling_val : (scaling m).val = Matrix.diagonal fun i => (scale m i : ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [scaling, monomial_apply, h]

private theorem scale_pair (i : Coord m) :
    (scale m (pairPerm m i) : ℂ) * scale m i = gramCoeff m (-1 : ℂˣ) i := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  by_cases h : i = mid m
  · simp [h, pairPerm_mid, scale, gramCoeff, hs]
  by_cases h' : i = mid' m
  · simp [h', pairPerm_mid', scale, gramCoeff, (mid_ne_mid' m).symm, hs]
  have hi : pairPerm m i ≠ mid m := fun e => h (by
    exact (pairPerm m).injective (e.trans (pairPerm_mid m).symm))
  have hi' : pairPerm m i ≠ mid' m := fun e => h' (by
    exact (pairPerm m).injective (e.trans (pairPerm_mid' m).symm))
  simp [scale, hi, hi', h, h', gramCoeff]

private theorem scale_form : (scaling m).valᵀ * (evenGram m false ℂ).val * (scaling m).val =
    (gramUnit m (-1 : ℂˣ)).val := by
  rw [scaling_val, Matrix.diagonal_transpose]
  ext i j
  simp only [evenGram, Bool.false_eq_true, ↓reduceIte]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, monomial_apply, gramUnit, monomial_apply]
  by_cases h : i = pairPerm m j
  · subst i
    simp [scale_pair]
  simp [h]

/-- Columns of the splitting basis, with the square root of the discriminant chosen to be `I`. -/
def basis : EvenGL m ℂ := scaling m * wingBasis m Complex.I Complex.I_ne_zero

theorem basis_form : (basis m).valᵀ * (evenGram m false ℂ).val * (basis m).val =
    (splitGram m : EvenGL m ℂ).val := by
  rw [basis, Units.val_mul, Matrix.transpose_mul]
  have h := wingBasis_transpose_mul_mul (m := m) (d := (-1 : ℂˣ)) Complex.I_ne_zero
    (by simp [Complex.I_sq])
  rw [← scale_form] at h
  simpa only [mul_assoc] using h

/-- Extend scalars, then express the operator in isotropic coordinates. -/
def changeBasis : EvenGL m ℝ →* EvenGL m ℂ :=
  (MulAut.conj (basis m)⁻¹).toMonoidHom.comp (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ))

theorem intertwine (x : EvenGL m ℝ) :
    Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) x * basis m = basis m * changeBasis m x := by
  change _ = basis m * ((basis m)⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) x * ((basis m)⁻¹)⁻¹)
  rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]

private theorem map_gram : (evenGram m false ℝ).val.map (algebraMap ℝ ℂ) = (evenGram m false ℂ).val := by
  ext i j
  by_cases h : i = pairPerm m j <;> simp [evenGram, monomial_apply, h]

theorem changeBasis_mem (x : EvenGL m ℝ) : changeBasis m x ∈ evenO m true ℂ ↔ x ∈ evenO m false ℝ := by
  rw [mem_isometries, mem_isometries]
  let W := basis m
  let X := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) x
  let Y := changeBasis m x
  let A := (evenGram m false ℂ).val
  have hx : X.val * W.val = W.val * Y.val := congrArg Units.val (intertwine m x)
  have hw : W.valᵀ * A * W.val = (evenGram m true ℂ).val := basis_form m
  have hu : IsUnit W.valᵀ := ⟨⟨W.valᵀ, W.invᵀ, by rw [← Matrix.transpose_mul, W.inv_val,
    Matrix.transpose_one], by rw [← Matrix.transpose_mul, W.val_inv, Matrix.transpose_one]⟩, rfl⟩
  have eq : W.valᵀ * (X.valᵀ * A * X.val) * W.val = Y.valᵀ * (evenGram m true ℂ).val * Y.val := by
    simp only [← mul_assoc]
    rw [← Matrix.transpose_mul, hx, Matrix.transpose_mul, mul_assoc (_ * _ * _), hx]
    simp only [← hw, mul_assoc]
  rw [← (Matrix.map_injective (algebraMap ℝ ℂ).injective).eq_iff]
  simp only [Matrix.map_mul, map_gram]
  change _ ↔ X.valᵀ * A * X.val = A
  conv_rhs => rw [← hu.mul_right_inj, ← Units.mul_left_inj W, eq, hw]

def read : evenO m false ℝ →* EvenGL m ℂ := (changeBasis m).comp (evenO m false ℝ).subtype

theorem read_isometry (x : evenO m false ℝ) : SplitIsometry (read m x).val :=
  splitIsometry_of_form ((changeBasis_mem m x.val).mpr x.property)

theorem read_det (x : evenO m false ℝ) : (read m x).val.det = 1 ↔ x.val.val.det = 1 := by
  have h := congrArg (fun y : EvenGL m ℂ => y.val.det) (intertwine m x.val)
  simp only [Units.val_mul, Matrix.det_mul] at h
  rw [mul_comm (basis m).val.det, mul_left_inj' (show (basis m).val.det ≠ 0 from
    (Matrix.GeneralLinearGroup.det (basis m)).ne_zero)] at h
  have he : algebraMap ℝ ℂ x.val.val.det = (read m x).val.det := by rw [RingHom.map_det]; exact h
  rw [← he, ← map_one (algebraMap ℝ ℂ), (algebraMap ℝ ℂ).injective.eq_iff]

theorem read_epsilon : read m (epsilon m false ℝ) = swapMatrix m := by
  apply mul_left_cancel (a := basis m)
  change basis m * changeBasis m (reflection m false ℝ) = _
  rw [← intertwine]
  have he : (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) (reflection m false ℝ)).val =
      (epsilonMatrix m : evenMat m ℂ) := by
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply]
    by_cases h : i = j <;> simp [reflection, monomial_apply, epsilonMatrix, h]
    split <;> simp
  apply Units.ext
  simp only [basis, Units.val_mul, he, scaling_val]
  rw [← mul_assoc,
    mul_assoc (Matrix.diagonal _), ← epsilonMatrix_mul_wingBasis]
  rw [← mul_assoc, epsilonMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

private theorem basis_middle :
    IsMiddleBlock (basis m).val ∧ IsMiddleBlock ((basis m)⁻¹).val := by
  rw [basis, mul_inv_rev, Units.val_mul, Units.val_mul]
  constructor
  · refine isMiddleBlock_mul ?_ (isMiddleBlock_wingBasis _ _)
    intro i j h
    left
    by_contra he
    have hij : i ≠ j := fun e => he (congrArg Fin.val e)
    exact h (by simp [scaling, monomial_apply, hij])
  · refine isMiddleBlock_mul (isMiddleBlock_wingBasis_inv _ _) ?_
    intro i j h
    left
    by_contra he
    have hij : i ≠ j := fun e => he (congrArg Fin.val e)
    exact h (by simp [scaling, monomial_inv_apply, Ne.symm hij])

private theorem middle_block {l : Coord m → ℤ} (hl : l (mid m) = l (mid' m))
    {Q : evenMat m ℂ} (hQ : IsMiddleBlock Q) : IsBlockDiagonal l Q := by
  have he (i : Coord m) (hi : i.val = m ∨ i.val = m+1) : l i = l (mid m) := by
    rcases hi with h | h
    · exact congrArg l (show i = mid m from Fin.ext h)
    · exact (congrArg l (show i = mid' m from Fin.ext h)).trans hl.symm
  intro i j hij
  by_contra hn
  rcases hQ i j hn with h | ⟨hi, hj⟩
  · exact hij (congrArg l (Fin.ext h))
  · exact hij ((he i hi).trans (he j hj).symm)

private theorem block_mul {l : Coord m → ℤ} {X Y : evenMat m ℂ}
    (hx : IsBlockDiagonal l X) (hy : IsBlockDiagonal l Y) : IsBlockDiagonal l (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : l i = l k
  · rw [hy k j (h ▸ hij), mul_zero]
  · rw [hx i k h, zero_mul]

/-- The change of basis preserves and reflects the Levi block condition whenever
the two coordinates of the anisotropic plane have the same label. -/
theorem read_block {l : Coord m → ℤ} (hl : l (mid m) = l (mid' m)) (x : evenO m false ℝ) :
    IsBlockDiagonal l (read m x).val ↔ IsBlockDiagonal l x.val.val := by
  have hw := middle_block m hl (basis_middle m).1
  have hw' := middle_block m hl (basis_middle m).2
  let X := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) x.val
  have hx : IsBlockDiagonal l X.val ↔ IsBlockDiagonal l x.val.val := by
    simp only [X, Matrix.GeneralLinearGroup.map_apply, IsBlockDiagonal,
      map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
  rw [← hx]
  have e : X * basis m = basis m * read m x := intertwine m x.val
  constructor
  · intro h
    rw [show X = basis m * read m x * (basis m)⁻¹ by rw [← e, mul_inv_cancel_right]]
    exact block_mul m (block_mul m hw h) hw'
  · intro h
    rw [show read m x = (basis m)⁻¹ * (X * basis m) by rw [e, inv_mul_cancel_left]]
    exact block_mul m hw' (block_mul m h hw)

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.EvenLift
