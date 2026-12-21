import Langlands.Global.GeneralLinearResidualHeightTilt

/-! # Concentrating height tests and approximation by finite sums -/
noncomputable section
open Filter Langlands.Analysis
open scoped Topology Classical
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- Product of translated and rescaled one-variable tests with an exponential
factor to control growth under reflected permutations. -/
def heightConcentration (f : ℂ → ℂ) (s : Z) (T K : ℝ) (z : Z) : ℂ :=
  Complex.exp ((K : ℂ) * ∑ i, (T * (z i - s i)) * (s i).re) * ∏ i, f (T * (z i - s i))

theorem heightConcentration_mem (n : ℕ) (s : Z) (T K : ℝ) :
    heightConcentration (heightAverage n) s T K ∈ heightShiftAlgebra b := by
  let y : Y := fun i => -(K * T * (s i).re)
  let c := Complex.exp ((K : ℂ) * ∑ i, (T * -s i) * (s i).re)
  let g : Fin b → Z → ℂ := fun i z => heightAverage n (T * (z i - s i))
  have hg (i : Fin b) : g i ∈ heightShiftAlgebra b := by
    convert heightAverage_mem n (-(T * s i)) (Pi.single i T) using 1
    funext z
    simp [g, Pi.single_apply, apply_ite Complex.ofReal, mul_ite]
    ring_nf
  have he : heightConcentration (heightAverage n) s T K =
      (c • heightShiftCharacter y) * ∏ i, g i := by
    funext z
    simp only [heightConcentration, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.prod_apply, g, heightShiftCharacter, y, c, ← Complex.exp_add]
    congr 2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [he]
  exact mul_mem ((heightShiftAlgebra b).smul_mem (heightShiftCharacter_mem y) c)
    (prod_mem fun i _ => hg i)

theorem heightConcentration_self (f : ℂ → ℂ) (hf : f 0 = 1) (s : Z) (T K : ℝ) :
    heightConcentration f s T K s = 1 := by simp [heightConcentration, hf]

theorem heightConcentration_average_self {n : ℕ} (hn : n ≠ 0) (s : Z) (T K : ℝ) :
    heightConcentration (heightAverage n) s T K s = 1 :=
  heightConcentration_self _ (by simp [heightAverage, hn]) s T K

theorem tendsto_heightConcentration (s : Z) (T K : ℝ) (z : Z) :
    Tendsto (fun n => heightConcentration (heightAverage n) s T K z) atTop
      (𝓝 (heightConcentration (dslope Complex.exp 0) s T K z)) := by
  unfold heightConcentration
  exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => tendsto_heightAverage _)

private theorem norm_heightConcentration (f : ℂ → ℂ) (s : Z) (T K : ℝ) (z : Z) :
    ‖heightConcentration f s T K z‖ =
      Real.exp (K * ∑ i, (T * (z i - s i)).re * (s i).re) * ∏ i, ‖f (T * (z i - s i))‖ := by
  simp only [heightConcentration, norm_mul, Complex.norm_exp, zero_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    norm_prod]

theorem heightConcentration_le (n : ℕ) (s : Z) (T K : ℝ) (z : Z) :
    ‖heightConcentration (heightAverage n) s T K z‖ ≤ Real.exp (scaledHeightTilt s z T K) := by
  rw [norm_heightConcentration, scaledHeightTilt, heightTilt, Real.exp_add, Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => heightAverage_le _ _)) (Real.exp_pos _).le

private theorem norm_shift_le_prod (w : Z) : 1 + ‖w‖ ≤ ∏ i, (1 + ‖w i‖) := by
  have h (i : Fin b) : 1 ≤ 1 + ‖w i‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [add_comm, ← le_sub_iff_add_le]
  apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (Finset.one_le_prod₀ fun i _ => h i))).mpr
  intro i
  rw [le_sub_iff_add_le, add_comm]
  simpa only [max_eq_left (h _)] using
    Finset.le_prod_max_one (Finset.mem_univ i) (fun j => 1 + ‖w j‖)

theorem heightConcentration_decay (s : Z) (T K : ℝ) (z : Z) :
    (1 + ‖T • (z - s)‖) * ‖heightConcentration (dslope Complex.exp 0) s T K z‖ ≤
      3 ^ b * Real.exp (scaledHeightTilt s z T K) := by
  have h := norm_shift_le_prod (T • (z - s))
  simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul] at h
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rw [norm_heightConcentration, mul_left_comm, ← Finset.prod_mul_distrib,
    scaledHeightTilt, heightTilt, Real.exp_add, Real.exp_sum, mul_left_comm (3 ^ b : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hp := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (by positivity) (norm_nonneg _))
    (fun i _ => exp_dslope_bound (T * (z i - s i)))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp

end Langlands.Global.GeneralLinearResidual
