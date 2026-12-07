import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # The Weyl discriminant in rank-two Harris matrix coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

private theorem det_pair_submatrix {F ι : Type*} [Field F] [DecidableEq ι]
    (M : Matrix ι ι F) {i j : ι} (h : i ≠ j) :
    (M.submatrix (Subtype.val : (↑({i, j} : Finset ι)) → ι) Subtype.val).det =
      M i i * M j j - M i j * M j i := by
  let f : Fin 2 → (↑({i, j} : Finset ι)) :=
    ![⟨i, by simp⟩, ⟨j, by simp⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f]
    · intro a
      rcases Finset.mem_insert.mp a.property with ha | ha
      · exact ⟨0, Subtype.ext ha.symm⟩
      · exact ⟨1, Subtype.ext (Finset.mem_singleton.mp ha).symm⟩
  let e := Equiv.ofBijective f hf
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  rfl

private abbrev MatrixUnitIndex := Fin 2 × Fin 2

private theorem coeff_two_matrixUnits {F : Type*} [Field F]
    (M : Matrix MatrixUnitIndex MatrixUnitIndex F) :
    M.charpoly.coeff 2 =
      let minor (i j : MatrixUnitIndex) := M i i * M j j - M i j * M j i
      minor (0, 0) (0, 1) + minor (0, 0) (1, 0) + minor (0, 0) (1, 1) +
        minor (0, 1) (1, 0) + minor (0, 1) (1, 1) + minor (1, 0) (1, 1) := by
  have hcard : Fintype.card MatrixUnitIndex - 2 = 2 := by decide
  have hpairs : (Finset.univ : Finset MatrixUnitIndex).powersetCard 2 =
      {{(0, 0), (0, 1)}, {(0, 0), (1, 0)}, {(0, 0), (1, 1)},
        {(0, 1), (1, 0)}, {(0, 1), (1, 1)}, {(1, 0), (1, 1)}} := by decide
  have hcoeff := Matrix.charpoly_coeff_eq_sum_minors M 2 (by decide)
  rw [hcard, hpairs] at hcoeff
  rw [hcoeff]
  simp only [neg_one_sq, one_mul]
  have h₀ : ({(0, 0), (0, 1)} : Finset MatrixUnitIndex) ∉
      ({{(0, 0), (1, 0)}, {(0, 0), (1, 1)}, {(0, 1), (1, 0)},
        {(0, 1), (1, 1)}, {(1, 0), (1, 1)}} : Finset (Finset MatrixUnitIndex)) := by decide
  have h₁ : ({(0, 0), (1, 0)} : Finset MatrixUnitIndex) ∉
      ({{(0, 0), (1, 1)}, {(0, 1), (1, 0)}, {(0, 1), (1, 1)},
        {(1, 0), (1, 1)}} : Finset (Finset MatrixUnitIndex)) := by decide
  have h₂ : ({(0, 0), (1, 1)} : Finset MatrixUnitIndex) ∉
      ({{(0, 1), (1, 0)}, {(0, 1), (1, 1)}, {(1, 0), (1, 1)}} :
        Finset (Finset MatrixUnitIndex)) := by decide
  have h₃ : ({(0, 1), (1, 0)} : Finset MatrixUnitIndex) ∉
      ({{(0, 1), (1, 1)}, {(1, 0), (1, 1)}} : Finset (Finset MatrixUnitIndex)) := by decide
  have h₄ : ({(0, 1), (1, 1)} : Finset MatrixUnitIndex) ∉
      ({{(1, 0), (1, 1)}} : Finset (Finset MatrixUnitIndex)) := by decide
  rw [Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_insert h₂,
    Finset.sum_insert h₃, Finset.sum_insert h₄, Finset.sum_singleton]
  rw [det_pair_submatrix M (by decide), det_pair_submatrix M (by decide),
    det_pair_submatrix M (by decide), det_pair_submatrix M (by decide),
    det_pair_submatrix M (by decide), det_pair_submatrix M (by decide)]
  abel

/-- In degree two the adjoint discriminant is the negative of the characteristic
polynomial discriminant divided by the matrix determinant. -/
theorem weylDiscriminant_fin_two {F : Type*} [Field F] (g : GeneralLinear 2 F) :
    weylDiscriminant g = 4 - g.val.trace ^ 2 / g.val.det := by
  rw [weylDiscriminant, ← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin 2) (Fin 2)),
    coeff_two_matrixUnits]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [toMatrix_linearAdjoint_sub_one_apply, Prod.mk.injEq, Fin.zero_ne_one,
    h10, and_false, false_and, and_self, ite_true, ite_false,
    Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_two]
  norm_num
  have hdet := g.det_ne_zero
  field_simp [hdet]
  rw [Matrix.det_fin_two]
  ring

end Langlands.BaseChange

namespace Langlands.Shimura

open Langlands.BaseChange Langlands.JacquetLanglands
open scoped ComplexConjugate

/-- In the rank-two boost coordinates the swap preserves the squared Hilbert–Schmidt
height and increases the absolute Weyl discriminant. -/
def HarrisRankTwoWeylDiscriminantStatement : Prop :=
  ∀ (t : ℝ) (z₀ z₁ : ℂ) (x y : GeneralLinear 2 ℂ),
    let c : ℂ := Real.cosh t
    let s : ℂ := Real.sinh t
    ‖z₀‖ = 1 → ‖z₁‖ = 1 →
    x.val = !![c * z₀, s * z₁; s * z₀, c * z₁] →
    y.val = !![s * z₀, c * z₁; c * z₀, s * z₁] →
    ‖weylDiscriminant x‖ ≤ ‖weylDiscriminant y‖ ∧
      (∑ i, ∑ j, ‖x.val i j‖ ^ 2) = ∑ i, ∑ j, ‖y.val i j‖ ^ 2

theorem harrisRankTwoWeylDiscriminant : HarrisRankTwoWeylDiscriminantStatement := by
  intro t z₀ z₁ x y c s hz₀ hz₁ hx hy
  let V : ℝ := ‖z₀ + z₁‖ ^ 2
  have hunit (z : ℂ) (hz : ‖z‖ = 1) : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hnonzero (z : ℂ) (hz : ‖z‖ = 1) : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hphase : (z₀ + z₁) ^ 2 = (V : ℂ) * (z₀ * z₁) := by
    have hsum : conj (z₀ + z₁) * (z₀ * z₁) = z₀ + z₁ := by
      rw [map_add, add_mul]
      calc
        _ = (conj z₀ * z₀) * z₁ + (conj z₁ * z₁) * z₀ := by ring
        _ = _ := by rw [hunit _ hz₀, hunit _ hz₁, one_mul, one_mul, add_comm]
    calc
      (z₀ + z₁) ^ 2 = (z₀ + z₁) * (conj (z₀ + z₁) * (z₀ * z₁)) := by
        rw [hsum, pow_two]
      _ = _ := by
        rw [← mul_assoc, mul_comm (z₀ + z₁) (conj (z₀ + z₁)),
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hratio : (z₀ + z₁) ^ 2 / (z₀ * z₁) = (V : ℂ) :=
    (div_eq_iff (mul_ne_zero (hnonzero _ hz₀) (hnonzero _ hz₁))).mpr hphase
  have hcs : c ^ 2 - s ^ 2 = 1 := by
    change (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1
    exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  have hdetx : x.val.det = z₀ * z₁ := by
    rw [hx, Matrix.det_fin_two_of, ← one_mul (z₀ * z₁), ← hcs]
    ring
  have hdety : y.val.det = -(z₀ * z₁) := by
    rw [hy, Matrix.det_fin_two_of, ← one_mul (z₀ * z₁), ← hcs]
    ring
  have htx : x.val.trace = c * (z₀ + z₁) := by
    rw [hx, Matrix.trace_fin_two_of, mul_add]
  have hty : y.val.trace = s * (z₀ + z₁) := by
    rw [hy, Matrix.trace_fin_two_of, mul_add]
  have hDiscx : ‖weylDiscriminant x‖ = |4 - Real.cosh t ^ 2 * V| := by
    rw [weylDiscriminant_fin_two, htx, hdetx, mul_pow, mul_div_assoc, hratio]
    change ‖4 - (Real.cosh t : ℂ) ^ 2 * (V : ℂ)‖ = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hDiscy : ‖weylDiscriminant y‖ = 4 + Real.sinh t ^ 2 * V := by
    rw [weylDiscriminant_fin_two, hty, hdety, div_neg, sub_neg_eq_add, mul_pow,
      mul_div_assoc, hratio]
    change ‖4 + (Real.sinh t : ℂ) ^ 2 * (V : ℂ)‖ = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    positivity
  constructor
  · rw [hDiscx, hDiscy]
    have hsum : ‖z₀ + z₁‖ ≤ 2 := by
      have h := norm_add_le z₀ z₁
      linarith
    have hV : V ≤ 4 := by
      change ‖z₀ + z₁‖ ^ 2 ≤ 4
      nlinarith [mul_nonneg (norm_nonneg (z₀ + z₁)) (sub_nonneg.mpr hsum)]
    have hcV : Real.cosh t ^ 2 * V - Real.sinh t ^ 2 * V = V := by
      simpa only [sub_mul, one_mul] using congrArg (fun r : ℝ => r * V)
        (Real.cosh_sq_sub_sinh_sq t)
    apply abs_le.mpr
    constructor
    · linarith
    · have hVnonneg : 0 ≤ V := sq_nonneg _
      linarith [mul_nonneg (sq_nonneg (Real.cosh t)) hVnonneg,
        mul_nonneg (sq_nonneg (Real.sinh t)) hVnonneg]
  · rw [hx, hy]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end Langlands.Shimura
