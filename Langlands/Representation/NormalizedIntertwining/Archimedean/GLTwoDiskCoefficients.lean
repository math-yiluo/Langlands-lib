import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoHolomorphicCoordinate
import Langlands.Representation.Archimedean.BanachModerateGrowth
import Mathlib.Analysis.Complex.Liouville

/-!
# Polynomially bounded disk coefficients of a holomorphic vector of `GL_2(ℝ)`

Let `ψ` be a smooth function of moderate growth on `GL_2(ℝ)` with
`2 R(E₁₁) ψ + 2i R(E₁₂) ψ = μ ψ`. Then `z ↦ (Im z)^{-μ/2} ψ(iw z)` is holomorphic on the upper half
plane. Transported to the unit disk by the Cayley map `w ↦ i(1 - w)/(1 + w)` and multiplied by
`(1 + w)^{-k}`, it has Taylor coefficients bounded by a polynomial in their index. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator Nat
open Complex Metric

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoDisk

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-! ## The Cayley map -/

/-- The Cayley map `w ↦ i (1 - w)/(1 + w)` from the unit disk onto the upper half plane. -/
def cayley (w : ℂ) : ℂ := I * (1 - w) / (1 + w)

/-- Its inverse `z ↦ (1 + iz)/(1 - iz)`. -/
def cayleyInv (z : ℂ) : ℂ := (1 + I * z) / (1 - I * z)

theorem one_add_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  have : w = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hw
  exact lt_irrefl _ hw

theorem one_sub_norm_le_norm_one_add (w : ℂ) : 1 - ‖w‖ ≤ ‖1 + w‖ := by
  have h := norm_sub_le (1 + w) w
  rw [add_sub_cancel_right, norm_one] at h
  linarith

theorem cayley_im (w : ℂ) : (cayley w).im = (1 - ‖w‖ ^ 2) / ‖1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [cayley, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re,
    Complex.add_im, Complex.normSq_apply]
  ring

theorem cayley_im_bounds {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - ‖w‖) / 4 ≤ (cayley w).im ∧ (cayley w).im ≤ 2 / (1 - ‖w‖) := by
  have hδ : 0 < 1 - ‖w‖ := by linarith
  have hn := one_sub_norm_le_norm_one_add w
  have hn2 : ‖1 + w‖ ≤ 2 := by
    calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hpos : 0 < ‖1 + w‖ := lt_of_lt_of_le hδ hn
  have hs := norm_nonneg w
  have hsq : ‖1 + w‖ ^ 2 ≤ 4 := by nlinarith
  have hsq' : (1 - ‖w‖) ^ 2 ≤ ‖1 + w‖ ^ 2 := pow_le_pow_left₀ hδ.le hn 2
  rw [cayley_im]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have h1 : (1 - ‖w‖) / 4 * ‖1 + w‖ ^ 2 ≤ (1 - ‖w‖) / 4 * 4 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hδ]
    have h1 : (1 + ‖w‖) * (1 - ‖w‖) ^ 2 ≤ 2 * (1 - ‖w‖) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith

theorem cayley_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayley w).im := by
  have h := (cayley_im_bounds hw).1
  have : 0 < 1 - ‖w‖ := by linarith
  linarith

theorem norm_cayley_le {w : ℂ} (hw : ‖w‖ < 1) : ‖cayley w‖ ≤ 2 / (1 - ‖w‖) := by
  have hδ : 0 < 1 - ‖w‖ := by linarith
  have hn := one_sub_norm_le_norm_one_add w
  have h1 : ‖1 - w‖ ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  rw [cayley, norm_div, norm_mul, Complex.norm_I, one_mul]
  exact div_le_div₀ (by norm_num) h1 hδ hn

theorem cayleyInv_cayley {w : ℂ} (hw : 1 + w ≠ 0) : cayleyInv (cayley w) = w := by
  unfold cayleyInv cayley
  have h2 : 1 - I * (I * (1 - w) / (1 + w)) = 2 / (1 + w) := by
    field_simp
    linear_combination -(1 - w) * Complex.I_sq
  have h1 : 1 + I * (I * (1 - w) / (1 + w)) = 2 * w / (1 + w) := by
    field_simp
    linear_combination (1 - w) * Complex.I_sq
  rw [h1, h2]
  field_simp

theorem one_sub_I_mul_ne_zero {z : ℂ} (hz : 0 < z.im) : 1 - I * z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem cayley_cayleyInv {z : ℂ} (hz : 0 < z.im) : cayley (cayleyInv z) = z := by
  have hne := one_sub_I_mul_ne_zero hz
  unfold cayleyInv cayley
  have h1 : 1 + (1 + I * z) / (1 - I * z) = 2 / (1 - I * z) := by
    field_simp
    ring
  have h2 : 1 - (1 + I * z) / (1 - I * z) = -2 * I * z / (1 - I * z) := by
    field_simp
    ring
  rw [h1, h2]
  field_simp
  linear_combination (-z) * Complex.I_sq

theorem norm_cayleyInv_lt {z : ℂ} (hz : 0 < z.im) : ‖cayleyInv z‖ < 1 := by
  have hne := one_sub_I_mul_ne_zero hz
  rw [cayleyInv, norm_div, div_lt_one (norm_pos_iff.mpr hne),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

theorem one_add_cayleyInv {z : ℂ} (hz : 0 < z.im) : 1 + cayleyInv z = 2 / (1 - I * z) := by
  have hne := one_sub_I_mul_ne_zero hz
  unfold cayleyInv
  field_simp
  ring

/-! ## The height of `iw z` -/

/-- The row-sum operator norm of a `2 × 2` real matrix is at most the sum of its entry norms. -/
theorem matrix_norm_le_sum (A : M2) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ ∑ i, ∑ j, ‖A i j‖₊ :=
    Finset.sup_le fun i _ =>
      Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖₊) (fun _ _ => zero_le)
        (Finset.mem_univ i)
  have h' := NNReal.coe_le_coe.mpr h
  simpa only [NNReal.coe_sum, coe_nnnorm] using h'

theorem norm_iwMat_le {z : ℂ} (hz : 0 < z.im) : ‖iwMat z‖ ≤ 1 + ‖z‖ + z.im := by
  refine (matrix_norm_le_sum _).trans ?_
  rw [iwMat_eq]
  have := Complex.abs_re_le_norm z
  simp [Fin.sum_univ_two, abs_of_pos hz]
  linarith

theorem norm_iwInvMat_le {z : ℂ} (hz : 0 < z.im) :
    ‖iwInvMat z‖ ≤ 1 + (1 + ‖z‖) * z.im⁻¹ := by
  refine (matrix_norm_le_sum _).trans ?_
  have := Complex.abs_re_le_norm z
  have hy : 0 < z.im⁻¹ := inv_pos.mpr hz
  simp [iwInvMat, Fin.sum_univ_two, abs_of_pos hz, abs_mul]
  nlinarith

theorem coe_iw_inv {z : ℂ} (hz : z.im ≠ 0) :
    (((iw z)⁻¹ : Langlands.GeneralLinear 2 ℝ) : M2) = iwInvMat z := by
  simp [iw, hz]

theorem unitHeight_iw_le {z : ℂ} (hz : 0 < z.im) :
    unitHeight (A := M2) (iw z) ≤ (1 + ‖z‖ + z.im) * (1 + z.im⁻¹) := by
  have h1 := norm_iwMat_le hz
  have h2 := norm_iwInvMat_le hz
  have hy : 0 < z.im⁻¹ := inv_pos.mpr hz
  have hn := norm_nonneg z
  unfold unitHeight
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith
  · rw [coe_iw hz.ne']
    nlinarith
  · rw [coe_iw_inv hz.ne']
    nlinarith

/-- On the unit disk, the height of `iw (cayley w)` is at most `25 (1 - ‖w‖)⁻²`. -/
theorem unitHeight_iw_cayley_le {w : ℂ} (hw : ‖w‖ < 1) :
    unitHeight (A := M2) (iw (cayley w)) ≤ 25 * (1 - ‖w‖)⁻¹ ^ 2 := by
  have hδ : 0 < 1 - ‖w‖ := by linarith
  set a := (1 - ‖w‖)⁻¹ with ha
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact one_le_inv₀ hδ |>.mpr (by linarith [norm_nonneg w])
  obtain ⟨hlo, hhi⟩ := cayley_im_bounds hw
  have hpos := cayley_im_pos hw
  have hnorm := norm_cayley_le hw
  have e2 : 2 / (1 - ‖w‖) = 2 * a := by rw [ha, div_eq_mul_inv]
  have hinv : (cayley w).im⁻¹ ≤ 4 * a := by
    calc (cayley w).im⁻¹ ≤ ((1 - ‖w‖) / 4)⁻¹ := inv_anti₀ (by positivity) hlo
      _ = 4 * a := by rw [inv_div, ha, div_eq_mul_inv]
  rw [e2] at hhi hnorm
  refine (unitHeight_iw_le hpos).trans ?_
  calc (1 + ‖cayley w‖ + (cayley w).im) * (1 + (cayley w).im⁻¹)
      ≤ (1 + 2 * a + 2 * a) * (1 + 4 * a) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ 25 * a ^ 2 := by nlinarith

/-! ## Powers of the imaginary part -/

theorem norm_ofReal_cpow_le {y A : ℝ} (hy : 0 < y) (hA : 1 ≤ A) (hlo : A⁻¹ ≤ y)
    (hhi : y ≤ A) (s : ℂ) : ‖(y : ℂ) ^ s‖ ≤ A ^ ⌈|s.re|⌉₊ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hA0 : 0 < A := by linarith
  have h1 : y ^ s.re ≤ A ^ |s.re| := by
    rcases le_or_gt 0 s.re with h | h
    · rw [abs_of_nonneg h]
      exact Real.rpow_le_rpow hy.le hhi h
    · rw [abs_of_neg h]
      calc y ^ s.re = y⁻¹ ^ (-s.re) := by
            rw [Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv]
        _ ≤ A ^ (-s.re) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hy.le) ((inv_le_comm₀ hy hA0).mpr hlo)
              (by linarith)
  calc y ^ s.re ≤ A ^ |s.re| := h1
    _ ≤ A ^ (⌈|s.re|⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hA (Nat.le_ceil _)
    _ = A ^ ⌈|s.re|⌉₊ := Real.rpow_natCast _ _

/-! ## The disk function -/

/-- The disk function `w ↦ (Im z)^{-μ/2} ψ(iw z) (1 + w)^{-k}` with `z = cayley w`. -/
def diskFun (μ : ℂ) (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  holoCoord μ ψ (cayley w) * ((1 + w) ^ k)⁻¹

theorem differentiableOn_cayley : DifferentiableOn ℂ cayley (ball 0 1) := by
  show DifferentiableOn ℂ (fun w : ℂ => I * (1 - w) / (1 + w)) (ball 0 1)
  exact DifferentiableOn.div (by fun_prop) (by fun_prop)
    (fun w hw => one_add_ne_zero (by simpa using hw))

theorem differentiableOn_diskFun {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (hholo : IsHoloEigen μ ψ) (k : ℕ) :
    DifferentiableOn ℂ (diskFun μ ψ k) (ball 0 1) := by
  have hmap : Set.MapsTo cayley (ball 0 1) upperHalf := fun w hw =>
    cayley_im_pos (by simpa using hw)
  have h1 := (differentiableOn_holoCoord hψ hholo).comp differentiableOn_cayley hmap
  have h2 : DifferentiableOn ℂ (fun w : ℂ => ((1 + w) ^ k)⁻¹) (ball 0 1) :=
    DifferentiableOn.inv (by fun_prop)
      (fun w hw => pow_ne_zero _ (one_add_ne_zero (by simpa using hw)))
  exact h1.mul h2

theorem nonneg_of_growth {ψ : Langlands.GeneralLinear 2 ℝ → ℂ} {C : ℝ} {N : ℕ}
    (hg : ∀ g, ‖ψ g‖ ≤ C * unitHeight (A := M2) g ^ N) : 0 ≤ C := by
  have h := (norm_nonneg _).trans (hg 1)
  have hp : 0 < unitHeight (A := M2) (1 : Langlands.GeneralLinear 2 ℝ) ^ N :=
    pow_pos (lt_of_lt_of_le one_pos (one_le_unitHeight _)) N
  exact (mul_nonneg_iff_of_pos_right hp).mp h

/-- The disk function grows at most polynomially in `(1 - ‖w‖)⁻¹`. -/
theorem norm_diskFun_le {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ} {C : ℝ} {N : ℕ}
    (hg : ∀ g, ‖ψ g‖ ≤ C * unitHeight (A := M2) g ^ N) (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖diskFun μ ψ k w‖ ≤ (4 ^ ⌈|(-μ / 2).re|⌉₊ * C * 25 ^ N) *
      (1 - ‖w‖)⁻¹ ^ (⌈|(-μ / 2).re|⌉₊ + 2 * N + k) := by
  set m := ⌈|(-μ / 2).re|⌉₊
  have hC := nonneg_of_growth hg
  have hδ : 0 < 1 - ‖w‖ := by linarith
  set a := (1 - ‖w‖)⁻¹ with ha
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact one_le_inv₀ hδ |>.mpr (by linarith [norm_nonneg w])
  obtain ⟨hlo, hhi⟩ := cayley_im_bounds hw
  have hpos := cayley_im_pos hw
  have h1 : ‖((cayley w).im : ℂ) ^ (-μ / 2)‖ ≤ (4 * a) ^ m := by
    refine norm_ofReal_cpow_le hpos (by linarith) ?_ ?_ _
    · rw [mul_inv, ha, inv_inv]
      calc 4⁻¹ * (1 - ‖w‖) = (1 - ‖w‖) / 4 := by ring
        _ ≤ _ := hlo
    · calc (cayley w).im ≤ 2 / (1 - ‖w‖) := hhi
        _ = 2 * a := by rw [ha, div_eq_mul_inv]
        _ ≤ 4 * a := by linarith
  have h2 : ‖ψ (iw (cayley w))‖ ≤ C * (25 * a ^ 2) ^ N :=
    (hg _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_trans zero_le_one (one_le_unitHeight _))
        (unitHeight_iw_cayley_le hw) N) hC)
  have h3 : ‖((1 + w) ^ k)⁻¹‖ ≤ a ^ k := by
    rw [norm_inv, norm_pow, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [ha]
    exact inv_anti₀ hδ (one_sub_norm_le_norm_one_add w)
  unfold diskFun holoCoord
  rw [norm_mul, norm_mul]
  calc ‖((cayley w).im : ℂ) ^ (-μ / 2)‖ * ‖ψ (iw (cayley w))‖ * ‖((1 + w) ^ k)⁻¹‖
      ≤ (4 * a) ^ m * (C * (25 * a ^ 2) ^ N) * a ^ k :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg hC (by positivity)))
    _ = (4 ^ m * C * 25 ^ N) * a ^ (m + 2 * N + k) := by ring

/-! ## Polynomially bounded Taylor coefficients -/

/-- **Disk coefficients.** If `ψ` is smooth, satisfies `2 R(E₁₁) ψ + 2i R(E₁₂) ψ = μ ψ` and
has moderate growth, then on the upper half plane
`(Im z)^{-μ/2} ψ(iw z) (1 + w)^{-k} = ∑ⱼ cⱼ wʲ` with `w = (1 + iz)/(1 - iz)`, for coefficients
`cⱼ` bounded by a polynomial in `j`. -/
theorem exists_diskCoefficients (k : ℕ) {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    {C : ℝ} {N : ℕ} (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ)
    (hholo : IsHoloEigen μ ψ) (hg : ∀ g, ‖ψ g‖ ≤ C * unitHeight (A := M2) g ^ N) :
    ∃ (c : ℕ → ℂ) (K : ℝ) (q : ℕ), (∀ j, ‖c j‖ ≤ K * (1 + j) ^ q) ∧
      ∀ z : ℂ, 0 < z.im → HasSum (fun j => c j * cayleyInv z ^ j)
        (holoCoord μ ψ z * ((1 + cayleyInv z) ^ k)⁻¹) := by
  set F := diskFun μ ψ k
  have hF : DifferentiableOn ℂ F (ball 0 1) := differentiableOn_diskFun hψ hholo k
  set m := ⌈|(-μ / 2).re|⌉₊
  set K0 : ℝ := 4 ^ m * C * 25 ^ N
  set q0 : ℕ := m + 2 * N + k
  have hK0 : 0 ≤ K0 := mul_nonneg (mul_nonneg (by positivity) (nonneg_of_growth hg))
    (by positivity)
  refine ⟨fun j => ((j ! : ℂ))⁻¹ * iteratedDeriv j F 0, K0 * 2 ^ (q0 + 1), q0 + 1, ?_, ?_⟩
  · intro j
    have hj : (0 : ℝ) < j + 2 := by positivity
    set R : ℝ := 1 - 1 / ((j : ℝ) + 2) with hRdef
    have hj1 : 0 < 1 / ((j : ℝ) + 2) := by positivity
    have hR : 0 < R := by
      rw [hRdef, sub_pos, div_lt_one hj]
      linarith
    have hR1 : R < 1 := by rw [hRdef]; linarith
    have hsph : ∀ w ∈ sphere (0 : ℂ) R, ‖F w‖ ≤ K0 * ((j : ℝ) + 2) ^ q0 := by
      intro w hw
      have hwn : ‖w‖ = R := by simpa using hw
      have h := norm_diskFun_le (μ := μ) hg k (show ‖w‖ < 1 by rw [hwn]; exact hR1)
      have e : (1 - ‖w‖)⁻¹ = (j : ℝ) + 2 := by
        rw [hwn, hRdef, sub_sub_cancel, one_div, inv_inv]
      rw [e] at h
      exact h
    have hdiff : DiffContOnCl ℂ F (ball 0 R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hR.ne']
      exact hF.mono (closedBall_subset_ball hR1)
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hdiff hsph
    have hRj : 2 / ((j : ℝ) + 2) ≤ R ^ j := by
      have hle : 1 / ((j : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hj]
        linarith
      have hb := one_add_mul_le_pow (a := -(1 / ((j : ℝ) + 2))) (by linarith) j
      have e1 : 1 + (j : ℝ) * -(1 / ((j : ℝ) + 2)) = 2 / ((j : ℝ) + 2) := by
        field_simp
        ring
      rw [e1] at hb
      rw [hRdef]
      calc 2 / ((j : ℝ) + 2) ≤ (1 + -(1 / ((j : ℝ) + 2))) ^ j := hb
        _ = (1 - 1 / ((j : ℝ) + 2)) ^ j := by ring
    have hfac : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    have hB : 0 ≤ K0 * ((j : ℝ) + 2) ^ q0 := mul_nonneg hK0 (by positivity)
    have hpow : ((j : ℝ) + 2) ^ (q0 + 1) ≤ (2 * (1 + j)) ^ (q0 + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    show ‖((j ! : ℂ))⁻¹ * iteratedDeriv j F 0‖ ≤ K0 * 2 ^ (q0 + 1) * (1 + (j : ℝ)) ^ (q0 + 1)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (j ! : ℝ)⁻¹ * ‖iteratedDeriv j F 0‖
        ≤ (j ! : ℝ)⁻¹ * (j ! * (K0 * ((j : ℝ) + 2) ^ q0) / R ^ j) :=
          mul_le_mul_of_nonneg_left hcauchy (by positivity)
      _ = K0 * ((j : ℝ) + 2) ^ q0 / R ^ j := by field_simp
      _ ≤ K0 * ((j : ℝ) + 2) ^ q0 / (2 / ((j : ℝ) + 2)) :=
          div_le_div_of_nonneg_left hB (by positivity) hRj
      _ = (K0 * ((j : ℝ) + 2) ^ (q0 + 1)) / 2 := by
          field_simp
          ring
      _ ≤ K0 * ((j : ℝ) + 2) ^ (q0 + 1) := half_le_self (mul_nonneg hK0 (by positivity))
      _ ≤ K0 * (2 * (1 + j)) ^ (q0 + 1) := mul_le_mul_of_nonneg_left hpow hK0
      _ = K0 * 2 ^ (q0 + 1) * (1 + (j : ℝ)) ^ (q0 + 1) := by rw [mul_pow]; ring
  · intro z hz
    have hw : cayleyInv z ∈ ball (0 : ℂ) 1 := by simpa using norm_cayleyInv_lt hz
    have h := Complex.hasSum_taylorSeries_on_ball hF hw
    have e : F (cayleyInv z) = holoCoord μ ψ z * ((1 + cayleyInv z) ^ k)⁻¹ := by
      simp only [F, diskFun, cayley_cayleyInv hz]
    rw [e] at h
    convert h using 1
    funext j
    simp only [sub_zero, smul_eq_mul]
    ring

end Langlands.NormalizedIntertwining.Archimedean.GLTwoDisk
