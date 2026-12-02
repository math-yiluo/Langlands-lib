import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Determinant and inverse entry-norm bounds -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open HarishChandraSchwartz Matrix

universe u v

variable {F : Type u} [NormedField F] [IsUltrametricDist F]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι F
local notation "G" => Mˣ

private theorem norm_det_le_of_entry_le (a : M) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i j, ‖a i j‖ ≤ R) : ‖a.det‖ ≤ R ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hR _)
  intro σ _
  rw [norm_units_zsmul, norm_prod]
  simpa only [Finset.prod_const, Finset.card_univ] using
    (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖a (σ i) i‖)
      (g := fun _ => R) (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i))

variable [Nonempty ι]

/-- Over an ultrametric normed field, the unit inverse admits an entry-norm bound in
terms of entries of the matrix and a lower bound for the determinant. The unit's inverse
norm supplies such a lower bound for the original determinant. -/
def UltrametricMatrixUnitDeterminantBoundStatement (F : Type u) [NormedField F] [IsUltrametricDist F]
    (ι : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  ∀ (g : (Matrix ι ι F)ˣ) (R : ℝ), 1 ≤ R →
    (entryNorm (g : Matrix ι ι F) ≤ R →
      entryNorm ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) ≤ R ^ Fintype.card ι / ‖(g : Matrix ι ι F).det‖) ∧
    (entryNorm ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) ≤ R →
      (R ^ Fintype.card ι)⁻¹ ≤ ‖(g : Matrix ι ι F).det‖)

/-- The unit inverse admits an entry-norm bound in terms of entries of the
matrix and a lower bound for the determinant. The unit's inverse norm supplies
such a lower bound for the original determinant. -/
def MatrixUnitDeterminantBoundStatement (F : Type u) [NormedField F] [IsUltrametricDist F]
    (ι : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  ∀ (g : (Matrix ι ι F)ˣ) (R : ℝ), 1 ≤ R →
    (entryNorm (g : Matrix ι ι F) ≤ R →
      entryNorm ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) ≤ R ^ Fintype.card ι / ‖(g : Matrix ι ι F).det‖) ∧
    (entryNorm ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) ≤ R →
      (R ^ Fintype.card ι)⁻¹ ≤ ‖(g : Matrix ι ι F).det‖)

theorem matrixUnitDeterminantBound : MatrixUnitDeterminantBoundStatement F ι := by
  classical
  intro g R hR
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  constructor
  · intro hg
    have hInv : ((g⁻¹ : G) : M) = (g : M).det⁻¹ • (g : M).adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
    apply entryNorm_le
    intro i j
    rw [hInv, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, div_eq_mul_inv, mul_comm (R ^ _),
      Matrix.adjugate_apply]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
    apply norm_det_le_of_entry_le _ _ hR0
    intro k l
    rw [Matrix.updateRow_apply]
    split_ifs with hkj
    · simp only [Pi.single_apply]
      split_ifs <;> simp_all
    · exact (norm_le_entryNorm _ _ _).trans hg
  · intro hg
    have hProd : ‖(g : M).det‖ * ‖((g⁻¹ : G) : M).det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, norm_one]
    have hDet : ‖((g⁻¹ : G) : M).det‖ ≤ R ^ Fintype.card ι :=
      norm_det_le_of_entry_le _ _ hR0 (fun i j => (norm_le_entryNorm _ i j).trans hg)
    have hRpos : 0 < R ^ Fintype.card ι := pow_pos (zero_lt_one.trans_le hR) _
    rw [← one_div, div_le_iff₀ hRpos]
    exact hProd.ge.trans (mul_le_mul_of_nonneg_left hDet (norm_nonneg _))

end Langlands.HarmonicAnalysis.UnitConjugation
