import Langlands.Covering.KazhdanPatterson.KPComplexSimpleFiber

/-!
# A continuation of the Jacquet integral across the wall of a simple reflection

See the Markdown page of this module.
-/

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.SimpleContinuation

open Langlands.GeneralLinear
open Langlands.Archimedean
open Langlands.KazhdanPatterson.SimpleStages
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open Langlands.LocalFactor.ComplexTate (traceChar direction)
open Langlands.Archimedean.ComplexSwapJacquet (chart ne_of_val_eq_succ lowerChart chartTorus
  chart_eq_mul contDiff_transvection contDiff_apply_of_val)
open Langlands.KazhdanPatterson.ComplexRegularizedTate (kernel kernel_eq_of_ne norm_kernel)

variable {r : ℕ}

/-! ## Real powers -/

theorem rpow_neg_le_two_rpow_mul {x q : ℝ} (hq : 0 ≤ q) (hx : 1 ≤ x) :
    x ^ (-q) ≤ 2 ^ q * (1 + x) ^ (-q) := by
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (-q) = (x⁻¹) ^ q := by rw [Real.rpow_neg hx0.le, Real.inv_rpow hx0.le]
  have h2 : (2 : ℝ) ^ q * (1 + x) ^ (-q) = (2 * (1 + x)⁻¹) ^ q := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity),
      Real.inv_rpow (by positivity)]
  rw [h1, h2]
  refine Real.rpow_le_rpow (by positivity) ?_ hq
  rw [show 2 * (1 + x)⁻¹ = 2 / (1 + x) by ring, le_div_iff₀ (by positivity), mul_add, mul_one,
    inv_mul_cancel₀ hx0.ne']
  linarith [inv_le_one_of_one_le₀ hx]

theorem one_le_two_rpow_mul {x q : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ x) (hx : x ≤ 1) :
    1 ≤ 2 ^ q * (1 + x) ^ (-q) := by
  have h2 : (2 : ℝ) ^ q * (1 + x) ^ (-q) = (2 * (1 + x)⁻¹) ^ q := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity),
      Real.inv_rpow (by positivity)]
  rw [h2]
  refine Real.one_le_rpow ?_ hq
  rw [show 2 * (1 + x)⁻¹ = 2 / (1 + x) by ring, le_div_iff₀ (by positivity)]
  linarith

/-! ## The kernel in an arbitrary real direction -/

/-- The kernel `K(v) = (v/|v|)^d |v|^(2σ-2)` is differentiable along `t ↦ v + t e` at `v ≠ 0`,
with derivative bounded by `(|d| + |2σ - 2 - d|) |e| |v|^(2 Re σ - 3)`. -/
theorem exists_hasDerivAt_kernel {v : ℂ} (hv : v ≠ 0) (d : ℤ) (σ e : ℂ) :
    ∃ D : ℂ, HasDerivAt (fun t : ℝ => kernel d σ (v + (t : ℂ) * e)) D 0 ∧
      ‖D‖ ≤ (‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖e‖ * ‖v‖ ^ (2 * σ.re - 3) := by
  set c : ℂ := σ - 1 - (d : ℂ) / 2 with hc
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  have hpath : HasDerivAt (fun t : ℝ => v + (t : ℂ) * e) e 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const e).const_add v
  have hv0 : v + ((0 : ℝ) : ℂ) * e ≠ 0 := by simpa using hv
  have h1 : HasDerivAt (fun t : ℝ => (v + (t : ℂ) * e) ^ d)
      ((d : ℂ) * (v + ((0 : ℝ) : ℂ) * e) ^ (d - 1) * e) 0 :=
    HasDerivAt.comp (h := fun t : ℝ => v + (t : ℂ) * e) (0 : ℝ)
      (hasDerivAt_zpow d (v + ((0 : ℝ) : ℂ) * e) (Or.inl hv0)) hpath
  set ip : ℝ := inner ℝ v e with hip
  have hsq : HasDerivAt (fun t : ℝ => ‖v + (t : ℂ) * e‖ ^ 2) (2 * ip) 0 := by
    have := hpath.norm_sq
    simpa [hip] using this
  have hslit : (((‖v + ((0 : ℝ) : ℂ) * e‖ ^ 2 : ℝ)) : ℂ) ∈ slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (pow_pos (norm_pos_iff.mpr hv0) 2)
  have h2 : HasDerivAt (fun t : ℝ => ((‖v + (t : ℂ) * e‖ ^ 2 : ℝ) : ℂ) ^ c)
      (c * (((‖v + ((0 : ℝ) : ℂ) * e‖ ^ 2 : ℝ)) : ℂ) ^ (c - 1) * ((2 * ip : ℝ) : ℂ)) 0 :=
    HasDerivAt.comp (h := fun t : ℝ => ((‖v + (t : ℂ) * e‖ ^ 2 : ℝ) : ℂ)) (0 : ℝ)
      (Complex.hasStrictDerivAt_cpow_const (c := c) hslit).hasDerivAt hsq.ofReal_comp
  have hprod := h1.mul h2
  have hev : (fun t : ℝ => kernel d σ (v + (t : ℂ) * e)) =ᶠ[𝓝 0]
      fun t : ℝ => (v + (t : ℂ) * e) ^ d * ((‖v + (t : ℂ) * e‖ ^ 2 : ℝ) : ℂ) ^ c := by
    have hcont : Continuous fun t : ℝ => v + (t : ℂ) * e := by fun_prop
    have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), v + (t : ℂ) * e ≠ 0 :=
      hcont.continuousAt.eventually_ne hv0
    filter_upwards [hne] with t ht
    exact kernel_eq_of_ne ht d σ
  have hN : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hn 2).ne'
  refine ⟨kernel d σ v * ((d : ℂ) * e / v + (2 * σ - 2 - d) * (ip : ℂ) / ((‖v‖ ^ 2 : ℝ) : ℂ)),
    (hprod.congr_of_eventuallyEq hev).congr_deriv ?_, ?_⟩
  · simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [kernel_eq_of_ne hv]
    set N : ℂ := ((‖v‖ ^ 2 : ℝ) : ℂ) with hNdef
    have hNc : N ^ (c - 1) = N ^ c * N⁻¹ := by
      rw [Complex.cpow_sub _ _ hN, Complex.cpow_one, div_eq_mul_inv]
    rw [hNc, zpow_sub₀ hv, zpow_one]
    have h2c : (2 : ℂ) * σ - 2 - d = 2 * c := by rw [hc]; ring
    rw [h2c]
    push_cast
    field_simp
    rw [show (2 * (σ - 1) - (d : ℂ)) / 2 = c by rw [hc]; ring]
    ring
  · rw [norm_mul, norm_kernel hv]
    have hip_le : |ip| ≤ ‖v‖ * ‖e‖ := abs_real_inner_le_norm v e
    have hfac : ‖(d : ℂ) * e / v + (2 * σ - 2 - d) * (ip : ℂ) / ((‖v‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖e‖ * ‖v‖⁻¹ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖2 * σ - 2 - (d : ℂ)‖ * |ip| / ‖v‖ ^ 2 ≤ ‖2 * σ - 2 - (d : ℂ)‖ * ‖e‖ * ‖v‖⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        calc ‖2 * σ - 2 - (d : ℂ)‖ * |ip| ≤ ‖2 * σ - 2 - (d : ℂ)‖ * (‖v‖ * ‖e‖) := by gcongr
          _ = ‖2 * σ - 2 - (d : ℂ)‖ * ‖e‖ * ‖v‖⁻¹ * ‖v‖ ^ 2 := by field_simp
      have h1 : ‖(d : ℂ)‖ * ‖e‖ / ‖v‖ = ‖(d : ℂ)‖ * ‖e‖ * ‖v‖⁻¹ := div_eq_mul_inv _ _
      have h3 : (‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖e‖ * ‖v‖⁻¹ =
          ‖(d : ℂ)‖ * ‖e‖ * ‖v‖⁻¹ + ‖2 * σ - 2 - (d : ℂ)‖ * ‖e‖ * ‖v‖⁻¹ := by ring
      linarith
    calc ‖v‖ ^ (2 * σ.re - 2) *
          ‖(d : ℂ) * e / v + (2 * σ - 2 - d) * (ip : ℂ) / ((‖v‖ ^ 2 : ℝ) : ℂ)‖
        ≤ ‖v‖ ^ (2 * σ.re - 2) * ((‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖e‖ * ‖v‖⁻¹) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖e‖ * ‖v‖ ^ (2 * σ.re - 3) := by
          rw [show 2 * σ.re - 3 = (2 * σ.re - 2) + (-1) by ring,
            Real.rpow_add hn, Real.rpow_neg_one]
          ring

/-! ## Uniform bounds on compact sets -/

/-- For a smooth function `h` on `GL_r(ℂ)` and a smooth curve `T` in `GL_r(ℂ)`, the functions
`w ↦ h(T w · g)` and their derivatives are bounded uniformly for `w` and `g` in compact sets. -/
theorem exists_bound_apply_mul {h : Langlands.GeneralLinear r ℂ → ℂ}
    {χ : ℕ → ℂˣ → ℂ} (hh : h ∈ principalSeries ℂ r χ) {T : ℂ → Langlands.GeneralLinear r ℂ}
    (hT : ContDiff ℝ ∞ fun w => (T w : Matrix (Fin r) (Fin r) ℂ))
    {B : Set ℂ} (hB : IsCompact B) {Kc : Set (Langlands.GeneralLinear r ℂ)} (hK : IsCompact Kc) :
    ∃ M, ∀ w ∈ B, ∀ g ∈ Kc, ‖h (T w * g)‖ ≤ M ∧
      ‖fderiv ℝ (fun w => h (T w * g)) w‖ ≤ M := by
  set U : Set (ℂ × Matrix (Fin r) (Fin r) ℂ) := {p | IsUnit p.2} with hUdef
  have hU : IsOpen U := Units.isOpen.preimage continuous_snd
  set E : ℂ × Matrix (Fin r) (Fin r) ℂ → ℂ :=
    fun p => unitsExtension h ((T p.1 : Matrix (Fin r) (Fin r) ℂ) * p.2) with hEdef
  have hE : ContDiffOn ℝ ∞ E U :=
    (contDiffOn_unitsExtension hh.1).comp ((hT.comp contDiff_fst).mul contDiff_snd).contDiffOn
      fun p hp => (Units.isUnit (T p.1)).mul hp
  have hfd : ContinuousOn (fderiv ℝ E) U := hE.continuousOn_fderiv_of_isOpen hU (by simp)
  set S := B ×ˢ ((fun g : Langlands.GeneralLinear r ℂ => (g : Matrix (Fin r) (Fin r) ℂ)) '' Kc)
  have hS : IsCompact S := hB.prod (hK.image Units.continuous_val)
  have hSU : S ⊆ U := by
    rintro ⟨w, X⟩ ⟨_, g, _, rfl⟩
    exact Units.isUnit g
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn (hE.continuousOn.mono hSU)
  obtain ⟨M₂, hM₂'⟩ := hS.exists_bound_of_continuousOn (hfd.mono hSU).norm
  have hM₂ : ∀ p ∈ S, ‖fderiv ℝ E p‖ ≤ M₂ := fun p hp => by simpa using hM₂' p hp
  refine ⟨max M₁ M₂, fun w hw g hg => ?_⟩
  have hmem : (w, (g : Matrix (Fin r) (Fin r) ℂ)) ∈ S := ⟨hw, g, hg, rfl⟩
  have hfun : (fun w => h (T w * g)) = fun w => E (w, (g : Matrix (Fin r) (Fin r) ℂ)) := by
    funext w
    simp only [hEdef]
    rw [← Units.val_mul, unitsExtension_val]
  have hdiff : DifferentiableAt ℝ E (w, (g : Matrix (Fin r) (Fin r) ℂ)) :=
    (hE.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (Units.isUnit g))
  have hd : HasFDerivAt (fun w => E (w, (g : Matrix (Fin r) (Fin r) ℂ)))
      ((fderiv ℝ E (w, (g : Matrix (Fin r) (Fin r) ℂ))).comp
        (ContinuousLinearMap.inl ℝ ℂ (Matrix (Fin r) (Fin r) ℂ))) w :=
    by
      have h1 : HasFDerivAt (fun e : ℂ => (e, (g : Matrix (Fin r) (Fin r) ℂ)))
          (ContinuousLinearMap.inl ℝ ℂ (Matrix (Fin r) (Fin r) ℂ)) w :=
        hasFDerivAt_prodMk_left w _
      exact hdiff.hasFDerivAt.comp w h1
  constructor
  · have hv : h (T w * g) = E (w, (g : Matrix (Fin r) (Fin r) ℂ)) := congrFun hfun w
    rw [hv]
    exact (hM₁ _ hmem).trans (le_max_left _ _)
  · rw [hfun, hd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hinl : ‖ContinuousLinearMap.inl ℝ ℂ (Matrix (Fin r) (Fin r) ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    calc ‖fderiv ℝ E (w, (g : Matrix (Fin r) (Fin r) ℂ))‖ *
          ‖ContinuousLinearMap.inl ℝ ℂ (Matrix (Fin r) (Fin r) ℂ)‖
        ≤ ‖fderiv ℝ E (w, (g : Matrix (Fin r) (Fin r) ℂ))‖ * 1 :=
          mul_le_mul_of_nonneg_left hinl (norm_nonneg _)
      _ ≤ max M₁ M₂ := by rw [mul_one]; exact (hM₂ _ hmem).trans (le_max_right _ _)

/-! ## Decay along the chart -/

/-- `h(s x(y) g) = (-1)^{kᵢ} K(y) h((1 + y⁻¹ E_ji) g)` for `h` in the principal series and
`y ≠ 0`, with `K = kernel (kⱼ - kᵢ) (tⱼ - tᵢ)`. -/
theorem apply_chart_mul_eq (k : Fin r → ℤ) (t : Fin r → ℂ) {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t)) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) {y : ℂ} (hy : y ≠ 0) (g : Langlands.GeneralLinear r ℂ) :
    h (chart i j hj y * g) =
      (-1 : ℂ) ^ (k i) * kernel (k j - k i) (t j - t i) y * h (lowerChart i j hj y⁻¹ * g) := by
  rw [chart_eq_mul i j hj y hy, mul_assoc, hh.2,
    SimpleFiber.principalSeriesCharacter_chartTorus k t hj hy]
  simp only [kernel, hy, ↓reduceIte]
  ring

theorem contDiff_apply_chart_mul {h : Langlands.GeneralLinear r ℂ → ℂ}
    {χ : ℕ → ℂˣ → ℂ} (hh : h ∈ principalSeries ℂ r χ) {i j : Fin r} (hj : (j : ℕ) = i + 1)
    (g : Langlands.GeneralLinear r ℂ) :
    ContDiff ℝ ∞ fun y => h (chart i j hj y * g) :=
  contDiff_apply_of_val hh.1 ((contDiff_const.mul (contDiff_transvection i j)).mul contDiff_const)

theorem contDiff_apply_lowerChart_mul {h : Langlands.GeneralLinear r ℂ → ℂ}
    {χ : ℕ → ℂˣ → ℂ} (hh : h ∈ principalSeries ℂ r χ) {i j : Fin r} (hj : (j : ℕ) = i + 1)
    (g : Langlands.GeneralLinear r ℂ) :
    ContDiff ℝ ∞ fun w => h (lowerChart i j hj w * g) :=
  contDiff_apply_of_val hh.1 ((contDiff_transvection j i).mul contDiff_const)

/-- **Decay along the chart.** For `h` in the principal series of `(k, t)` with
`Re(tᵢ - tⱼ) ≥ -1` and `g` in a compact set, `|h(s x(y) g)| ≤ C (1 + |y|)^{-(2 + 2 Re(tᵢ - tⱼ))}`
and the derivative in `y` is bounded by `C (1 + |y|)^{-(3 + 2 Re(tᵢ - tⱼ))}`. -/
theorem exists_decay_chart {k : Fin r → ℤ} {t : Fin r → ℂ} {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t)) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) (hσ : -1 ≤ (t i - t j).re)
    {Kc : Set (Langlands.GeneralLinear r ℂ)} (hK : IsCompact Kc) :
    ∃ C, 0 ≤ C ∧ ∀ g ∈ Kc, ∀ y : ℂ,
      ‖h (chart i j hj y * g)‖ ≤ C * (1 + ‖y‖) ^ (-(2 + 2 * (t i - t j).re)) ∧
      ‖fderiv ℝ (fun y => h (chart i j hj y * g)) y‖ ≤
        C * (1 + ‖y‖) ^ (-(3 + 2 * (t i - t j).re)) := by
  set q : ℝ := 2 + 2 * (t i - t j).re with hq
  have hq0 : 0 ≤ q := by linarith
  have hq3 : -(3 + 2 * (t i - t j).re) = -(q + 1) := by rw [hq]; ring
  rw [hq3]
  have hK2 : 2 * (t j - t i).re - 2 = -q := by simp only [hq, Complex.sub_re]; ring
  have hK3 : 2 * (t j - t i).re - 3 = -(q + 1) := by simp only [hq, Complex.sub_re]; ring
  obtain ⟨Mc, hMc⟩ := exists_bound_apply_mul hh (T := chart i j hj)
    (contDiff_const.mul (contDiff_transvection i j)) (isCompact_closedBall (0 : ℂ) 1) hK
  obtain ⟨Ml, hMl⟩ := exists_bound_apply_mul hh (T := lowerChart i j hj)
    (contDiff_transvection j i) (isCompact_closedBall (0 : ℂ) 1) hK
  set M : ℝ := max Mc 0
  set L : ℝ := max Ml 0
  set c₀ : ℝ := ‖((k j - k i : ℤ) : ℂ)‖ + ‖2 * (t j - t i) - 2 - ((k j - k i : ℤ) : ℂ)‖
  have hc₀ : 0 ≤ c₀ := by positivity
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  refine ⟨2 ^ (q + 1) * (M + (c₀ + 1) * L), by positivity, fun g hg y => ?_⟩
  have h2q : (2 : ℝ) ^ q ≤ 2 ^ (q + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hX0 : 0 ≤ (1 + ‖y‖) ^ (-q) := by positivity
  have hX1 : 0 ≤ (1 + ‖y‖) ^ (-(q + 1)) := by positivity
  have hS : 0 ≤ M + (c₀ + 1) * L := by positivity
  rcases le_total ‖y‖ 1 with hy | hy
  · have hb := hMc y (mem_closedBall_zero_iff.mpr hy) g hg
    have h1 := one_le_two_rpow_mul hq0 (norm_nonneg y) hy
    have h1' := one_le_two_rpow_mul (by linarith : 0 ≤ q + 1) (norm_nonneg y) hy
    have hMS : M ≤ M + (c₀ + 1) * L := by nlinarith
    constructor
    · calc ‖h (chart i j hj y * g)‖ ≤ M := hb.1.trans (le_max_left _ _)
        _ ≤ (M + (c₀ + 1) * L) * 1 := by rw [mul_one]; exact hMS
        _ ≤ (M + (c₀ + 1) * L) * (2 ^ q * (1 + ‖y‖) ^ (-q)) :=
          mul_le_mul_of_nonneg_left h1 hS
        _ ≤ (M + (c₀ + 1) * L) * (2 ^ (q + 1) * (1 + ‖y‖) ^ (-q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2q hX0) hS
        _ = 2 ^ (q + 1) * (M + (c₀ + 1) * L) * (1 + ‖y‖) ^ (-q) := by ring
    · calc ‖fderiv ℝ (fun y => h (chart i j hj y * g)) y‖ ≤ M := hb.2.trans (le_max_left _ _)
        _ ≤ (M + (c₀ + 1) * L) * 1 := by rw [mul_one]; exact hMS
        _ ≤ (M + (c₀ + 1) * L) * (2 ^ (q + 1) * (1 + ‖y‖) ^ (-(q + 1))) :=
          mul_le_mul_of_nonneg_left h1' hS
        _ = 2 ^ (q + 1) * (M + (c₀ + 1) * L) * (1 + ‖y‖) ^ (-(q + 1)) := by ring
  · have hyn : 0 < ‖y‖ := by linarith
    have hy0 : y ≠ 0 := norm_pos_iff.mp hyn
    have hinv : y⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ hy
    have hρ := hMl y⁻¹ hinv g hg
    have hρ1 : ‖h (lowerChart i j hj y⁻¹ * g)‖ ≤ L := hρ.1.trans (le_max_left _ _)
    have hρ2 : ‖fderiv ℝ (fun w => h (lowerChart i j hj w * g)) y⁻¹‖ ≤ L :=
      hρ.2.trans (le_max_left _ _)
    have hpos : ‖((-1 : ℂ) ^ (k i))‖ = 1 := by simp
    constructor
    · rw [apply_chart_mul_eq k t hh hj hy0 g, norm_mul, norm_mul, hpos, one_mul,
        norm_kernel hy0, hK2]
      calc ‖y‖ ^ (-q) * ‖h (lowerChart i j hj y⁻¹ * g)‖ ≤ ‖y‖ ^ (-q) * L :=
            mul_le_mul_of_nonneg_left hρ1 (by positivity)
        _ ≤ (2 ^ q * (1 + ‖y‖) ^ (-q)) * L :=
            mul_le_mul_of_nonneg_right (rpow_neg_le_two_rpow_mul hq0 hy) hL
        _ ≤ (2 ^ (q + 1) * (1 + ‖y‖) ^ (-q)) * (M + (c₀ + 1) * L) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right h2q hX0) (by nlinarith) hL ?_
            positivity
        _ = 2 ^ (q + 1) * (M + (c₀ + 1) * L) * (1 + ‖y‖) ^ (-q) := by ring
    · set ψ : ℂ → ℂ := fun y => h (chart i j hj y * g) with hψdef
      set ρ : ℂ → ℂ := fun w => h (lowerChart i j hj w * g) with hρdef
      have hψc : ContDiff ℝ ∞ ψ := contDiff_apply_chart_mul hh hj g
      have hρc : ContDiff ℝ ∞ ρ := contDiff_apply_lowerChart_mul hh hj g
      have hbound : ∀ e : ℂ, ‖fderiv ℝ ψ y e‖ ≤ ((c₀ + 1) * L * ‖y‖ ^ (-(q + 1))) * ‖e‖ := by
        intro e
        have hpath : HasDerivAt (fun s : ℝ => y + (s : ℂ) * e) e 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const e).const_add y
        have hA : HasDerivAt (fun s : ℝ => ψ (y + (s : ℂ) * e)) (fderiv ℝ ψ y e) 0 :=
          ((hψc.differentiable (by simp)) y).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpath
            (by simp)
        obtain ⟨DK, hDK, hDKb⟩ := exists_hasDerivAt_kernel hy0 (k j - k i) (t j - t i) e
        have hinvd : HasDerivAt (fun s : ℝ => (y + (s : ℂ) * e)⁻¹) (-(y ^ 2)⁻¹ * e) 0 :=
          HasDerivAt.comp_of_eq (0 : ℝ) (hasDerivAt_inv hy0) hpath (by simp)
        have hρd : HasDerivAt (fun s : ℝ => ρ ((y + (s : ℂ) * e)⁻¹))
            (fderiv ℝ ρ y⁻¹ (-(y ^ 2)⁻¹ * e)) 0 :=
          ((hρc.differentiable (by simp)) y⁻¹).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hinvd
            (by simp)
        have hB := (hDK.mul hρd).const_mul ((-1 : ℂ) ^ (k i))
        have hev : (fun s : ℝ => ψ (y + (s : ℂ) * e)) =ᶠ[𝓝 0] fun s : ℝ => (-1 : ℂ) ^ (k i) *
            (kernel (k j - k i) (t j - t i) (y + (s : ℂ) * e) * ρ ((y + (s : ℂ) * e)⁻¹)) := by
          have hcont : Continuous fun s : ℝ => y + (s : ℂ) * e := by fun_prop
          have hne : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), y + (s : ℂ) * e ≠ 0 :=
            hcont.continuousAt.eventually_ne (by simpa using hy0)
          filter_upwards [hne] with s hs
          simp only [hψdef, hρdef]
          rw [apply_chart_mul_eq k t hh hj hs g]
          ring
        have heq := hA.unique (hB.congr_of_eventuallyEq hev)
        rw [heq]
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        rw [norm_mul, hpos, one_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_kernel hy0, hK2]
        rw [hK3] at hDKb
        have h1 : ‖DK‖ * ‖ρ y⁻¹‖ ≤ c₀ * ‖e‖ * ‖y‖ ^ (-(q + 1)) * L :=
          mul_le_mul hDKb hρ1 (norm_nonneg _) (by positivity)
        have h3 : ‖fderiv ℝ ρ y⁻¹ (-(y ^ 2)⁻¹ * e)‖ ≤ L * (‖y‖ ^ 2)⁻¹ * ‖e‖ := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [norm_mul, norm_neg, norm_inv, norm_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ2 (by positivity))
            (norm_nonneg _)
        have h4 : ‖y‖ ^ (-q) * (‖y‖ ^ 2)⁻¹ ≤ ‖y‖ ^ (-(q + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hyn.le, ← Real.rpow_add hyn]
          exact Real.rpow_le_rpow_of_exponent_le hy (by push_cast; linarith)
        have h2 : ‖y‖ ^ (-q) * ‖fderiv ℝ ρ y⁻¹ (-(y ^ 2)⁻¹ * e)‖ ≤
            L * ‖e‖ * ‖y‖ ^ (-(q + 1)) := by
          calc ‖y‖ ^ (-q) * ‖fderiv ℝ ρ y⁻¹ (-(y ^ 2)⁻¹ * e)‖
              ≤ ‖y‖ ^ (-q) * (L * (‖y‖ ^ 2)⁻¹ * ‖e‖) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = L * ‖e‖ * (‖y‖ ^ (-q) * (‖y‖ ^ 2)⁻¹) := by ring
            _ ≤ L * ‖e‖ * ‖y‖ ^ (-(q + 1)) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
        calc ‖DK‖ * ‖ρ y⁻¹‖ + ‖y‖ ^ (-q) * ‖fderiv ℝ ρ y⁻¹ (-(y ^ 2)⁻¹ * e)‖
            ≤ c₀ * ‖e‖ * ‖y‖ ^ (-(q + 1)) * L + L * ‖e‖ * ‖y‖ ^ (-(q + 1)) := add_le_add h1 h2
          _ = (c₀ + 1) * L * ‖y‖ ^ (-(q + 1)) * ‖e‖ := by ring
      have hop := ContinuousLinearMap.opNorm_le_bound _ (by positivity) hbound
      have hY : ‖y‖ ^ (-(q + 1)) ≤ 2 ^ (q + 1) * (1 + ‖y‖) ^ (-(q + 1)) :=
        rpow_neg_le_two_rpow_mul (by linarith) hy
      calc ‖fderiv ℝ ψ y‖ ≤ (c₀ + 1) * L * ‖y‖ ^ (-(q + 1)) := hop
        _ ≤ (c₀ + 1) * L * (2 ^ (q + 1) * (1 + ‖y‖) ^ (-(q + 1))) :=
            mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ (M + (c₀ + 1) * L) * (2 ^ (q + 1) * (1 + ‖y‖) ^ (-(q + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 ^ (q + 1) * (M + (c₀ + 1) * L) * (1 + ‖y‖) ^ (-(q + 1)) := by ring


/-! ## The continuation -/

/-- The derivative of `y ↦ h(s x(y) g)` in the real direction `1`. -/
def chartDeriv {i j : Fin r} (hj : (j : ℕ) = i + 1) (h : Langlands.GeneralLinear r ℂ → ℂ)
    (g : Langlands.GeneralLinear r ℂ) (y : ℂ) : ℂ :=
  lineDeriv ℝ (fun y => h (chart i j hj y * g)) y 1

/-- The continuation `(4πi)⁻¹ ∫_X χ̄(X) ∫_y ē(y) ∂₁[h(s x(y) g_X)] dy dX` of the Jacquet integral
across the wall `Re(tᵢ - tⱼ) = 0`, in the stage coordinates of `w₀ = w₁ τ`. -/
def continuation {i j : Fin r} (hj : (j : ℕ) = i + 1) (h : Langlands.GeneralLinear r ℂ → ℂ) :
    ℂ :=
  (4 * (Real.pi : ℂ) * I)⁻¹ * ∫ X, stageIntegrand (cofactor i j)
      (fun g => ∫ y, traceChar (-y) * chartDeriv hj h g y ∂complexStandardMeasure.measure) X
    ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j))

theorem stageIntegrand_const_mul (w : Equiv.Perm (Fin r)) (c : ℂ)
    (f : Langlands.GeneralLinear r ℂ → ℂ) (x : InversionRoot w → ℂ) :
    stageIntegrand w (fun g => c * f g) x = c * stageIntegrand w f x := by
  simp only [stageIntegrand]
  ring

theorem four_pi_I_ne_zero : (4 * (Real.pi : ℂ) * I) ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) I_ne_zero

section Fiber

variable {χ : ℕ → ℂˣ → ℂ} {h : Langlands.GeneralLinear r ℂ → ℂ} {i j : Fin r}

theorem chartDeriv_eq (hh : h ∈ principalSeries ℂ r χ) (hj : (j : ℕ) = i + 1)
    (g : Langlands.GeneralLinear r ℂ) (y : ℂ) :
    chartDeriv hj h g y = fderiv ℝ (fun y => h (chart i j hj y * g)) y 1 :=
  ((contDiff_apply_chart_mul hh hj g).differentiable (by simp) y).lineDeriv_eq_fderiv

theorem hasLineDerivAt_chartDeriv (hh : h ∈ principalSeries ℂ r χ) (hj : (j : ℕ) = i + 1)
    (g : Langlands.GeneralLinear r ℂ) (y : ℂ) :
    HasLineDerivAt ℝ (fun y => h (chart i j hj y * g)) (chartDeriv hj h g y) y 1 :=
  ((contDiff_apply_chart_mul hh hj g).differentiable (by simp) y).lineDifferentiableAt
    |>.hasLineDerivAt

theorem continuous_chartDeriv (hh : h ∈ principalSeries ℂ r χ) (hj : (j : ℕ) = i + 1)
    (g : Langlands.GeneralLinear r ℂ) : Continuous (chartDeriv hj h g) := by
  have hc := (contDiff_apply_chart_mul hh hj g).continuous_fderiv (by simp)
  have : chartDeriv hj h g = fun y => fderiv ℝ (fun y => h (chart i j hj y * g)) y 1 :=
    funext (chartDeriv_eq hh hj g)
  rw [this]
  exact hc.clm_apply continuous_const

theorem norm_chartDeriv_le (hh : h ∈ principalSeries ℂ r χ) (hj : (j : ℕ) = i + 1)
    (g : Langlands.GeneralLinear r ℂ) (y : ℂ) :
    ‖chartDeriv hj h g y‖ ≤ ‖fderiv ℝ (fun y => h (chart i j hj y * g)) y‖ := by
  rw [chartDeriv_eq hh hj g y]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simp

end Fiber

/-- Decay of `y ↦ h(s x(y) g)` and of its derivative at a single `g`, with one exponent. -/
theorem exists_decay_fiber {k : Fin r → ℤ} {t : Fin r → ℂ} {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t)) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) (hσ : -1 ≤ (t i - t j).re) (g : Langlands.GeneralLinear r ℂ) :
    ∃ C, ∀ y : ℂ,
      ‖h (chart i j hj y * g)‖ ≤ C * (1 + ‖y‖) ^ (-(2 + 2 * (t i - t j).re)) ∧
      ‖chartDeriv hj h g y‖ ≤ C * (1 + ‖y‖) ^ (-(2 + 2 * (t i - t j).re)) := by
  obtain ⟨C, hC0, hC⟩ := exists_decay_chart hh hj hσ (isCompact_singleton (x := g))
  refine ⟨C, fun y => ⟨(hC g rfl y).1, ?_⟩⟩
  refine (norm_chartDeriv_le hh hj g y).trans ((hC g rfl y).2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ hC0
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by linarith)

/-- **Integration by parts on a fiber.** -/
theorem integral_traceChar_neg_mul_chartDeriv {k : Fin r → ℤ} {t : Fin r → ℂ}
    {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t)) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) (ht : 0 < (t i - t j).re) (g : Langlands.GeneralLinear r ℂ) :
    ∫ y, traceChar (-y) * chartDeriv hj h g y ∂complexStandardMeasure.measure =
      4 * (Real.pi : ℂ) * I *
        ∫ y, traceChar (-y) * h (chart i j hj y * g) ∂complexStandardMeasure.measure := by
  obtain ⟨C, hC⟩ := exists_decay_fiber hh hj (by linarith) g
  have hp : 2 < 2 + 2 * (t i - t j).re := by linarith
  rw [complexStandardMeasure_measure]
  exact ComplexRegularizedTate.integral_traceChar_neg_mul_deriv (hasLineDerivAt_chartDeriv hh hj g)
    (ComplexRegularizedTate.integrable_of_decay (contDiff_apply_chart_mul hh hj g).continuous hp
      fun y => (hC y).1)
    (ComplexRegularizedTate.integrable_of_decay (continuous_chartDeriv hh hj g) hp
      fun y => (hC y).2)

/-- **The continuation agrees with the Jacquet integral** for `h` in the principal series of
`(k, t)` with `Re(tᵢ - tⱼ) > 0` whose Jacquet integrand is integrable. -/
theorem continuation_eq {k : Fin r → ℤ} {t : Fin r → ℂ} {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t)) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) (ht : 0 < (t i - t j).re)
    (hint : Integrable (kpComplexCoordinateJacquetIntegrand h)
      (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))))) :
    continuation hj h = kpComplexCoordinateJacquetIntegral h := by
  rw [kpComplexCoordinateJacquetIntegral_eq_stages hj hh.1.continuous hint, continuation]
  have hfun : (fun g => ∫ y, traceChar (-y) * chartDeriv hj h g y
      ∂complexStandardMeasure.measure) = fun g => 4 * (Real.pi : ℂ) * I *
        ∫ y, traceChar (-y) * h (chart i j hj y * g) ∂complexStandardMeasure.measure :=
    funext fun g => integral_traceChar_neg_mul_chartDeriv hh hj ht g
  simp_rw [hfun, stageIntegrand_const_mul]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ four_pi_I_ne_zero, one_mul]

/-- **The continuation of an intertwined vector.** For `f` in the principal series of `(k, s)`
with `0 < Re(sᵢ - sⱼ) < 1/2` whose Jacquet integrand is integrable,
`continuation (I_τ f) = (-1)^{kᵢ} γ(kᵢ - kⱼ, sᵢ - sⱼ) J(f)`. -/
theorem continuation_intertwiningIntegral {k : Fin r → ℤ} {s : Fin r → ℂ}
    {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) (hs0 : 0 < (s i - s j).re) (hs1 : (s i - s j).re < 1 / 2)
    (hint : Integrable (kpComplexCoordinateJacquetIntegrand f)
      (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))))) :
    continuation hj (kpComplexIntertwiningIntegral (Equiv.swap i j) f) =
      (-1 : ℂ) ^ (k i) * ComplexRegularizedTate.gammaFactor (k i - k j) (s i - s j) *
        kpComplexCoordinateJacquetIntegral f := by
  set d : ℤ := k i - k j
  set σ : ℂ := s i - s j
  have hfiber : ∀ g : Langlands.GeneralLinear r ℂ,
      ∫ y, traceChar (-y) * chartDeriv hj (kpComplexIntertwiningIntegral (Equiv.swap i j) f) g y
        ∂complexStandardMeasure.measure =
      (-1 : ℂ) ^ (k i) * ComplexRegularizedTate.gammaFactor d σ * (4 * (Real.pi : ℂ) * I *
        ∫ y, traceChar (-y) * f (chart i j hj y * g) ∂complexStandardMeasure.measure) := by
    intro g
    obtain ⟨C, hC⟩ := exists_decay_fiber hf hj (by linarith) g
    have hp : 2 < 2 + 2 * σ.re := by linarith
    set φ : ℂ → ℂ := fun y => f (chart i j hj y * g) with hφ
    have hφc : Continuous φ := (contDiff_apply_chart_mul hf hj g).continuous
    have hφ'c := continuous_chartDeriv hf hj g
    have hder := hasLineDerivAt_chartDeriv hf hj g
    have hconv : (fun y => kpComplexIntertwiningIntegral (Equiv.swap i j) f
        (chart i j hj y * g)) = fun y => (-1 : ℂ) ^ (k i) *
          ∫ v, kernel d σ v * φ (y + v) ∂Langlands.LocalFactor.ComplexTate.measure := by
      funext y
      exact SimpleFiber.intertwiningIntegral_chart_mul k s hj hf.2 y g
    have hD : ∀ y, chartDeriv hj (kpComplexIntertwiningIntegral (Equiv.swap i j) f) g y =
        (-1 : ℂ) ^ (k i) * ∫ v, kernel d σ v * chartDeriv hj f g (y + v) ∂Langlands.LocalFactor.ComplexTate.measure := by
      intro y
      have hl := ComplexRegularizedTate.hasLineDerivAt_kernel_conv d hs0 (by linarith) hφc hφ'c
        hder hp (fun y => (hC y).1) (fun y => (hC y).2) y
      have hl' : HasLineDerivAt ℝ (fun y => (-1 : ℂ) ^ (k i) *
          ∫ v, kernel d σ v * φ (y + v) ∂Langlands.LocalFactor.ComplexTate.measure)
          ((-1 : ℂ) ^ (k i) * ∫ v, kernel d σ v * chartDeriv hj f g (y + v) ∂Langlands.LocalFactor.ComplexTate.measure)
          y 1 := by
        unfold HasLineDerivAt at hl ⊢
        exact hl.const_mul _
      rw [chartDeriv, hconv]
      exact hl'.lineDeriv
    have hT := (ComplexRegularizedTate.integral_traceChar_neg_mul_kernel_conv_deriv d hs0 hs1 hφc
      hφ'c hder hp (fun y => (hC y).1) (fun y => (hC y).2)).2
    rw [complexStandardMeasure_measure]
    simp_rw [hD]
    simp_rw [← mul_assoc, mul_comm (traceChar _) ((-1 : ℂ) ^ (k i)), mul_assoc]
    rw [integral_const_mul, hT]
    ring
  rw [kpComplexCoordinateJacquetIntegral_eq_stages hj hf.1.continuous hint, continuation]
  simp_rw [hfiber, stageIntegrand_const_mul]
  rw [integral_const_mul, integral_const_mul]
  field_simp [four_pi_I_ne_zero]

/-- The factor of `kpComplexJacquetFactor` for `τ = (i j)`, `j = i + 1`, is
`(-1)^{kᵢ} γ(kᵢ - kⱼ, sᵢ - sⱼ)`. -/
theorem kpComplexJacquetFactor_swap (k : Fin r → ℤ) (s : Fin r → ℂ) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) :
    kpComplexJacquetFactor (Equiv.swap i j) k s =
      (-1 : ℂ) ^ (k i) * ComplexRegularizedTate.gammaFactor (k i - k j) (s i - s j) := by
  have hfilter : (Finset.univ : Finset (Fin r × Fin r)).filter
      (fun p => p.1 < p.2 ∧ Equiv.swap i j p.2 < Equiv.swap i j p.1) = {(i, j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    have := isInversionRoot_swap_iff hj a b
    simpa [IsInversionRoot, Equiv.swap_inv] using this
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [kpComplexJacquetFactor, hfilter, Finset.prod_singleton]
  simp only [kpComplexEpsilonFactor, inv_inv, Langlands.LocalFactor.Archimedean.complexTateEpsilon,
    kpComplexLFactor, ComplexRegularizedTate.gammaFactor]
  rw [show k j - k i = -(k i - k j) by ring, Int.natAbs_neg, mul_div_assoc,
    mul_div_mul_left _ _ hπ]
  ring

end Langlands.KazhdanPatterson.SimpleContinuation
