import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergMatrix
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergFrame
import Langlands.Endoscopy.SU21.JacquetProof

/-! # Split dilation and the phase torus of a multipliable wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.GroupScheme.SU3Root SU21
open Langlands.Archimedean.RealBlockFourierFinite
open scoped ComplexConjugate

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "U₃" => SU21.group ℝ ℂ
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℂ
local notation "W₃" => w ℝ ℂ
local notation "r₂" => ((Real.sqrt 2 / 2 : ℝ) : ℂ)

/-- Real coordinate on the skew line, with orientation chosen for the inverse kernel. -/
def skewCoord (t : ℝ) : TraceZero ℝ ℂ :=
  ⟨-Complex.I * t, by
    change -Complex.I * (t : ℂ) + conjugation ℝ ℂ (-Complex.I * t) = 0
    simp [real_conjugation]⟩

/-- Upper Heisenberg element for a plane and a central coordinate. -/
def upperMatrix (x : ℂ × ℝ) : U₃ := n (-r₂ * conj x.1) (skewCoord x.2)

/-- The opposite element with the same coordinates. -/
def lowerMatrix (x : ℂ × ℝ) : U₃ := W₃ * upperMatrix x * W₃

theorem exists_upperMatrix (b : ℂ) (c : TraceZero ℝ ℂ) : ∃ x, upperMatrix x = n b c := by
  have hr : r₂ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc := bar_traceZero c
  rw [real_conjugation] at hc
  have hc' : c.val.re = 0 := by
    have he := congrArg Complex.re hc
    simp only [Complex.conj_re, Complex.neg_re] at he
    linarith
  have he : skewCoord (-c.val.im) = c := by
    apply Subtype.ext
    apply Complex.ext <;> simp [skewCoord, hc']
  refine ⟨(conj (b / -r₂), -c.val.im), ?_⟩
  change n (-r₂ * conj (conj (b / -r₂))) (skewCoord (-c.val.im)) = _
  rw [starRingEnd_self_apply, mul_div_cancel₀ _ (neg_ne_zero.mpr hr), he]

/-- First column in inverse coordinates. -/
theorem lowerMatrix_column (x : ℂ × ℝ) (i : Fin 3) :
    (((lowerMatrix x)⁻¹).val : Mat₃) i 0 =
      ![1, -r₂ * x.1, ((‖x.1‖ ^ 2 / 4 : ℝ) : ℂ) + Complex.I * x.2] i := by
  rw [lowerMatrix, upperMatrix, mul_inv_rev, mul_inv_rev, w_inv, n_inv]
  change (gram ℂ * (((n (-(-r₂ * conj x.1)) (-(skewCoord x.2))).val : Mat₃) * gram ℂ)) i 0 = _
  rw [n_entries]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  have hz : (‖x.1‖ : ℂ) ^ 2 = x.1 * conj x.1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  fin_cases i <;> simp [gram, Matrix.mul_apply, Fin.sum_univ_three, pivot, real_conjugation,
    skewCoord, map_ofNat, hz]
  ring_nf
  rw [hs]
  ring

/-- The compact phase with first diagonal entry `exp(-iδ)`. -/
def phaseMatrix (δ : ℝ) : U₃ :=
  m ℝ ℂ (Units.mk0 (expMode (-1) δ) (Complex.exp_ne_zero _))

/-- Logarithmic coordinate on the split torus. -/
def splitMatrix (s : ℝ) : U₃ :=
  m ℝ ℂ (Units.mk0 (Real.exp s : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'))

private theorem column_m (g : U₃) (a : ℂˣ) (i : Fin 3) :
    ((g * m ℝ ℂ a).val : Mat₃) i 0 = (g.val : Mat₃) i 0 * a.val := by
  change ((g.val : Mat₃) * (diagonal (fieldInvolution ℝ ℂ) a : Mat₃)) i 0 = _
  rw [diagonal_val]
  simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem column_torus (g : U₃) (δ s : ℝ) (i : Fin 3) :
    ((g * phaseMatrix δ * splitMatrix s).val : Mat₃) i 0 =
      (g.val : Mat₃) i 0 * (expMode (-1) δ * (Real.exp s : ℂ)) := by
  rw [phaseMatrix, splitMatrix, column_m, column_m, mul_assoc]
  rfl

theorem w_phaseMatrix (δ : ℝ) : W₃ * phaseMatrix δ = phaseMatrix δ * W₃ := by
  let a := Units.mk0 (expMode (-1) δ) (Complex.exp_ne_zero _)
  have ha : (barUnit (fieldInvolution ℝ ℂ) a)⁻¹ = a := by
    apply Units.ext
    rw [Units.val_inv_eq_inv_val, barUnit_val, fieldInvolution_bar, real_conjugation]
    change (conj (expMode (-1) δ))⁻¹ = expMode (-1) δ
    simp [expMode, ← Complex.exp_conj, ← Complex.exp_neg]
  change (W₃)⁻¹ * m ℝ ℂ a = _
  rw [w_mul_m, ha, w_inv]
  rfl

theorem w_splitMatrix (s : ℝ) : W₃ * splitMatrix s = splitMatrix (-s) * W₃ := by
  let a (t : ℝ) := Units.mk0 (Real.exp t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')
  have ha : (barUnit (fieldInvolution ℝ ℂ) (a s))⁻¹ = a (-s) := by
    apply Units.ext
    rw [Units.val_inv_eq_inv_val, barUnit_val, fieldInvolution_bar, real_conjugation]
    simp only [a, Units.val_mk0, Real.exp_neg, Complex.ofReal_inv, Complex.conj_ofReal]
  change (W₃)⁻¹ * m ℝ ℂ (a s) = _
  rw [w_mul_m, ha, w_inv]
  rfl

theorem splitMatrix_inv (s : ℝ) : (splitMatrix s)⁻¹ = splitMatrix (-s) := by
  let a (t : ℝ) := Units.mk0 (Real.exp t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')
  have ha : (a s)⁻¹ = a (-s) := by
    apply Units.ext
    rw [Units.val_inv_eq_inv_val]
    simp only [a, Units.val_mk0, Real.exp_neg, Complex.ofReal_inv]
  exact Subtype.ext ((diagonal_inv (fieldInvolution ℝ ℂ) (a s)).symm.trans (congrArg _ ha))

/-- A unit logarithmic split step has weights one on the plane and two on the center. -/
theorem splitMatrix_dilates (x : ℂ × ℝ) :
    splitMatrix 1 * upperMatrix x * (splitMatrix 1)⁻¹ = upperMatrix (dilation x) := by
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq, splitMatrix_inv]
  let a := Units.mk0 (Real.exp (-1) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have ha : (a : ℂ) = (Real.exp 1 : ℂ)⁻¹ := by simp only [a, Units.val_mk0, Real.exp_neg, Complex.ofReal_inv]
  have he : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have ht : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, one_add_one_eq_two]
  have hr : algebraMap ℝ ℂ (Real.exp 2) * ((a : ℂ) * conjugation ℝ ℂ (a : ℂ)) = 1 := by
    change (Real.exp 2 : ℂ) * _ = 1
    rw [ht, Complex.ofReal_mul, ha, real_conjugation, map_inv₀,
      Complex.conj_ofReal]
    field_simp
  change n _ _ * m ℝ ℂ a = m ℝ ℂ a * _
  rw [n_mul_m _ _ a _ hr]
  apply congrArg (m ℝ ℂ a * ·)
  unfold upperMatrix
  congr 1
  · simp only [ha, real_conjugation, dilation, Prod.map_fst, Complex.real_smul,
      map_inv₀, Complex.conj_ofReal, map_mul]
    field_simp
  · apply Subtype.ext
    change algebraMap ℝ ℂ (Real.exp 2) * (-Complex.I * (x.2 : ℂ)) =
      -Complex.I * ((Real.exp 2 * x.2 : ℝ) : ℂ)
    change (Real.exp 2 : ℂ) * _ = _
    rw [Complex.ofReal_mul]
    ring

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
