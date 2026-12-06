import Langlands.Shimura.PEL.HarrisShelstadRankOneAdjointMeasure
import Langlands.Shimura.Unitary.SignatureProductTraceForm

/-! Real trace densities for a rank-one orbit with positive real off-diagonal entry. -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The skew-adjoint matrix with scalar coordinate `v.1` and traceless coordinates `v.2`. -/
def rankOneLieMatrix (r : ℕ) : (ℝ × V) →ₗ[ℝ] Mat :=
  Complex.I • ((LinearMap.fst ℝ ℝ V).smulRight (1 : Mat) +
    (rankOneSignatureMatrix r).comp (LinearMap.snd ℝ ℝ V))

theorem rankOneLieMatrix_entries (r : ℕ) (a x : ℝ) (z : ℂ) :
    rankOneLieMatrix r (a, x, z) =
      !![Complex.I * (↑a + ↑x), Complex.I * z;
        Complex.I * (↑(rankOneSignatureSign r) * star z), Complex.I * (↑a - ↑x)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneLieMatrix, rankOneSignatureMatrix, Matrix.smul_apply, Complex.real_smul,
      sub_eq_add_neg, mul_add]

/-- An adapted list of infinitesimal directions. The first two commute with the base point
`(x, ρ)`, and the other two give transverse directions. -/
def rankOneLieDirections (r : ℕ) (x ρ : ℝ) : Fin 4 → Mat :=
  ![rankOneLieMatrix r (1, 0, 0), rankOneLieMatrix r (0, x, (ρ : ℂ)),
    rankOneLieMatrix r (0, 0, Complex.I), rankOneLieMatrix r (0, 1, 0)]

/-- Restrict the adapted directions to the infinitesimal centralizer. -/
def rankOneCentralizerDirections (r : ℕ) (x ρ : ℝ) (i : Fin 2) : Mat :=
  rankOneLieDirections r x ρ (Fin.castAdd 2 i)

/-- The real trace form on a single matrix factor. -/
def rankOneRealTraceForm : LinearMap.BilinForm ℝ Mat :=
  (LinearMap.mul ℝ Mat).compr₂
    (Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ))

theorem rankOneRealTraceForm_apply (X Y : Mat) :
    rankOneRealTraceForm X Y = (Matrix.trace (X * Y)).re := rfl

/-- The Gram matrix in any list of matrix directions. -/
def rankOneTraceGram {d : ℕ} (X : Fin d → Mat) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => rankOneRealTraceForm (X i) (X j)

private theorem rankOneRealTraceForm_lieMatrix (r : ℕ) (a b x y : ℝ) (z w : ℂ) :
    rankOneRealTraceForm (rankOneLieMatrix r (a, x, z)) (rankOneLieMatrix r (b, y, w)) =
      -2 * (a * b + x * y + rankOneSignatureSign r * (z.re * w.re + z.im * w.im)) := by
  rw [rankOneRealTraceForm_apply, rankOneLieMatrix_entries, rankOneLieMatrix_entries, trace_fin_two]
  simp [mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem rankOneTraceGram_lieDirections (r : ℕ) (x ρ : ℝ) :
    rankOneTraceGram (rankOneLieDirections r x ρ) =
      !![-2, 0, 0, 0;
        0, -2 * (x ^ 2 + rankOneSignatureSign r * ρ ^ 2), 0, -2 * x;
        0, 0, -2 * rankOneSignatureSign r, 0;
        0, -2 * x, 0, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneTraceGram, rankOneLieDirections, rankOneRealTraceForm_lieMatrix, pow_two]

theorem rankOneTraceGram_centralizerDirections (r : ℕ) (x ρ : ℝ) :
    rankOneTraceGram (rankOneCentralizerDirections r x ρ) =
      !![-2, 0; 0, -2 * (x ^ 2 + rankOneSignatureSign r * ρ ^ 2)] := by
  have h := rankOneTraceGram_lieDirections r x ρ
  ext i j
  change rankOneTraceGram (rankOneLieDirections r x ρ) (Fin.castAdd 2 i) (Fin.castAdd 2 j) = _
  rw [h]
  fin_cases i <;> fin_cases j <;> rfl

theorem det_rankOneTraceGram_lieDirections (r : ℕ) (x ρ : ℝ) :
    (rankOneTraceGram (rankOneLieDirections r x ρ)).det = 16 * ρ ^ 2 := by
  let A := rankOneTraceGram (rankOneLieDirections r x ρ)
  have hrow (j : Fin 3) : A 0 j.succ = 0 := by
    change rankOneTraceGram (rankOneLieDirections r x ρ) 0 j.succ = 0
    rw [rankOneTraceGram_lieDirections]
    fin_cases j <;> rfl
  have h00 : A 0 0 = -2 := by
    change rankOneTraceGram (rankOneLieDirections r x ρ) 0 0 = -2
    rw [rankOneTraceGram_lieDirections]
    rfl
  have hsub : A.submatrix Fin.succ (0 : Fin 4).succAbove =
      !![-2 * (x ^ 2 + rankOneSignatureSign r * ρ ^ 2), 0, -2 * x;
        0, -2 * rankOneSignatureSign r, 0;
        -2 * x, 0, -2] := by
    change (rankOneTraceGram (rankOneLieDirections r x ρ)).submatrix
      Fin.succ (0 : Fin 4).succAbove = _
    rw [rankOneTraceGram_lieDirections]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change A.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h00, hrow, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, hsub]
  rw [Matrix.det_fin_three]
  simp
  linear_combination 16 * ρ ^ 2 * rankOneSignatureSign_sq r

theorem det_rankOneTraceGram_centralizerDirections (r : ℕ) (x ρ : ℝ) :
    (rankOneTraceGram (rankOneCentralizerDirections r x ρ)).det =
      4 * rankOneQuadraticForm (rankOneSignatureSign r) (x, (ρ : ℂ)) := by
  rw [rankOneTraceGram_centralizerDirections, Matrix.det_fin_two_of, rankOneQuadraticForm]
  simp [Complex.normSq_ofReal, pow_two]
  ring

/-- The ambient and centralizer densities for the real trace form in the adapted directions. -/
def HarrisShelstadRankOneTraceGramStatement : Prop :=
  ∀ (r : ℕ) (x ρ : ℝ), 0 < ρ →
    Real.sqrt |(rankOneTraceGram (rankOneLieDirections r x ρ)).det| = 4 * ρ ∧
      Real.sqrt |(rankOneTraceGram (rankOneCentralizerDirections r x ρ)).det| =
        2 * Real.sqrt |rankOneQuadraticForm (rankOneSignatureSign r) (x, (ρ : ℂ))|

theorem harrisShelstadRankOneTraceGram : HarrisShelstadRankOneTraceGramStatement := by
  intro r x ρ hρ
  constructor
  · have h16 : Real.sqrt 16 = 4 := by
      convert Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num) using 1
      norm_num
    rw [det_rankOneTraceGram_lieDirections, abs_of_nonneg (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_sq hρ.le]
    rw [h16]
  · have h4 : Real.sqrt 4 = 2 := by
      convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1
      norm_num
    rw [det_rankOneTraceGram_centralizerDirections, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [h4]

end Langlands.Shimura.KottwitzReal
