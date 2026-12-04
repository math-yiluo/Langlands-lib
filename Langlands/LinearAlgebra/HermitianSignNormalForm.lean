import Langlands.LinearAlgebra.HermitianDiagonalization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # A sign normal form for nonsingular complex Hermitian matrices -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace Langlands.Sesquilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every nonsingular complex Hermitian matrix is congruent to a diagonal
matrix whose entries are `1` or `-1`. -/
theorem exists_conjTranspose_mul_eq_diagonal_signs
    (G : (Matrix ι ι ℂ)ˣ) (hG : (G.val : Matrix ι ι ℂ)ᴴ = G.val) :
    ∃ (P : (Matrix ι ι ℂ)ˣ) (b : ι → Bool),
      (P.val : Matrix ι ι ℂ)ᴴ * G.val * P.val =
        Matrix.diagonal (fun i => if b i then 1 else -1) := by
  let c := (starRingEnd ℂ)
  have hg (i j : ι) : c (G.val i j) = G.val j i :=
    congrArg (fun A : Matrix ι ι ℂ => A j i) hG
  obtain ⟨Q, d, hQ, hdiag, hd, hdn⟩ :=
    exists_congr_diagonal_of_hermitian (c := c) (by norm_num) (fun z => star_star z) hg
  have hdn' (i : ι) : d i ≠ 0 := hdn (Matrix.isUnits_det_units G).ne_zero i
  have hdre (i : ι) : (↑(d i).re : ℂ) = d i := RCLike.conj_eq_iff_re.mp (hd i)
  have hr (i : ι) : (d i).re ≠ 0 := by
    intro he
    apply hdn' i
    rw [← hdre i, he, Complex.ofReal_zero]
  let t : ι → ℂ := fun i => ((Real.sqrt |(d i).re|)⁻¹ : ℝ)
  let b : ι → Bool := fun i => decide (0 < (d i).re)
  let P₀ := Q.map c
  have hP₀ : IsUnit P₀ := by
    apply (Matrix.isUnit_iff_isUnit_det P₀).mpr
    rw [show P₀.det = c Q.det from (RingHom.map_det _ _).symm]
    exact (star_ne_zero.mpr hQ).isUnit
  have hpstar : P₀ᴴ = Qᵀ := by
    ext i j
    exact star_star _
  have ht (i : ι) : t i ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hr i)))
  have hu : IsUnit (Matrix.diagonal t) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)).isUnit
  let P := hP₀.unit * hu.unit
  refine ⟨P, b, ?_⟩
  change (P₀ * Matrix.diagonal t)ᴴ * G.val * (P₀ * Matrix.diagonal t) =
    Matrix.diagonal (fun i => if b i then 1 else -1)
  have htstar : (Matrix.diagonal t)ᴴ = Matrix.diagonal t := by
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext fun i => Complex.conj_ofReal _)
  calc
    _ = Matrix.diagonal t * (Qᵀ * G.val * P₀) * Matrix.diagonal t := by
      simp only [Matrix.conjTranspose_mul, htstar, hpstar, mul_assoc]
    _ = _ := ?_
  rw [show Qᵀ * G.val * P₀ = Matrix.diagonal d from hdiag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [t, b, decide_eq_true_eq]
  have hts : ((Real.sqrt |(d i).re|)⁻¹ * (d i).re *
      (Real.sqrt |(d i).re|)⁻¹) = (d i).re / |(d i).re| := by
    calc
      _ = (d i).re * (Real.sqrt |(d i).re| * Real.sqrt |(d i).re|)⁻¹ := by
        rw [mul_inv]
        ring
      _ = _ := by rw [Real.mul_self_sqrt (abs_nonneg _), div_eq_mul_inv]
  rw [show (((Real.sqrt |(d i).re|)⁻¹ : ℝ) : ℂ) * d i * (((Real.sqrt |(d i).re|)⁻¹ : ℝ) : ℂ) =
      (((d i).re / |(d i).re| : ℝ) : ℂ) by
    rw [← hts, Complex.ofReal_mul, Complex.ofReal_mul, hdre i]]
  split_ifs with h
  · rw [abs_of_pos h, div_self (hr i), Complex.ofReal_one]
  · have hn := lt_of_le_of_ne (le_of_not_gt h) (hr i)
    rw [abs_of_neg hn, div_neg, div_self (hr i), Complex.ofReal_neg, Complex.ofReal_one]

end Langlands.Sesquilinear
