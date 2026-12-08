import Langlands.Covering.KazhdanPatterson.KPComplexSimpleStages

/-!
# The intertwining integral of a simple reflection on the chart

See the Markdown page of this module.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Complex
open scoped ComplexConjugate

namespace Langlands.KazhdanPatterson.SimpleFiber

open Langlands.GeneralLinear
open Langlands.Archimedean
open Langlands.KazhdanPatterson.SimpleStages
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open Langlands.LocalFactor.ComplexTate (measure direction)
open Langlands.Archimedean.ComplexSwapJacquet (chart chart_val ne_of_val_eq_succ lowerChart
  chartTorus chartUnipotent chart_eq_mul)
open Langlands.KazhdanPatterson.ComplexRegularizedTate (kernel)

local instance : Measure.IsAddHaarMeasure measure :=
  Measure.IsAddHaarMeasure.smul volume (by simp) (by simp)

variable {r : ℕ}

/-! ## Inversion on `ℂ` -/

theorem abs_det_fderiv_inv (u : ℂ) :
    |(((ContinuousLinearMap.toSpanSingleton ℂ (-(u ^ 2)⁻¹) : ℂ →L[ℂ] ℂ).restrictScalars ℝ :
      ℂ →L[ℝ] ℂ)).det| = (‖u‖ ^ 4)⁻¹ := by
  change |LinearMap.det (((ContinuousLinearMap.toSpanSingleton ℂ (-(u ^ 2)⁻¹) : ℂ →L[ℂ] ℂ) :
    ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)| = _
  rw [LinearMap.det_restrictScalars,
    show LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ (-(u ^ 2)⁻¹) : ℂ →L[ℂ] ℂ) :
      ℂ →ₗ[ℂ] ℂ) = -(u ^ 2)⁻¹ from ContinuousLinearMap.det_toSpanSingleton _,
    Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
  rw [norm_neg, norm_inv, norm_pow]
  ring

/-- The change of variables `v = u⁻¹` on `ℂ`: `dv = |u|⁻⁴ du`. -/
theorem integral_comp_inv (g : ℂ → ℂ) :
    ∫ v, g v ∂measure = ∫ u, (((‖u‖ ^ 4)⁻¹ : ℝ) : ℂ) * g u⁻¹ ∂measure := by
  have hs : MeasurableSet ({0}ᶜ : Set ℂ) := (measurableSet_singleton 0).compl
  have hderiv : ∀ x ∈ ({0}ᶜ : Set ℂ), HasFDerivWithinAt (fun z : ℂ => z⁻¹)
      (((ContinuousLinearMap.toSpanSingleton ℂ (-(x ^ 2)⁻¹) : ℂ →L[ℂ] ℂ).restrictScalars ℝ))
      {0}ᶜ x :=
    fun x hx => ((hasFDerivAt_inv (Set.mem_compl_singleton_iff.mp hx)).restrictScalars
      ℝ).hasFDerivWithinAt
  have hinj : Set.InjOn (fun z : ℂ => z⁻¹) {0}ᶜ := fun a _ b _ h => inv_injective h
  have himage : (fun z : ℂ => z⁻¹) '' {0}ᶜ = {0}ᶜ := by
    ext z
    simp only [Set.mem_image, Set.mem_compl_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact inv_ne_zero hw
    · intro hz
      exact ⟨z⁻¹, inv_ne_zero hz, inv_inv z⟩
  have hnull : Langlands.LocalFactor.ComplexTate.measure {0} = 0 := by
    simp [Langlands.LocalFactor.ComplexTate.measure]
  have hres : Langlands.LocalFactor.ComplexTate.measure.restrict {0}ᶜ =
      Langlands.LocalFactor.ComplexTate.measure :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr hnull)
  have h := integral_image_eq_integral_abs_det_fderiv_smul measure hs hderiv hinj g
  rw [himage, hres] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [abs_det_fderiv_inv, Complex.real_smul]

/-! ## The chart -/

theorem swap_eq_permutation (i j : Fin r) :
    Matrix.GeneralLinearGroup.swap ℂ i j = permutation r ℂ (Equiv.swap i j) := by
  apply Units.ext
  rw [permutation_coe, Equiv.swap_inv]
  rfl

theorem chart_mul_chart {i j : Fin r} (hj : (j : ℕ) = i + 1) (v y : ℂ) :
    chart i j hj v * chart i j hj y =
      lowerChart i j hj v *
        Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) y := by
  have hP : (permutation r ℂ (Equiv.swap i j))⁻¹ = permutation r ℂ (Equiv.swap i j) := by
    rw [permutation_inv, Equiv.swap_inv]
  have hL : permutation r ℂ (Equiv.swap i j) *
      Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) v *
        (permutation r ℂ (Equiv.swap i j))⁻¹ = lowerChart i j hj v := by
    apply Units.ext
    rw [permutation_conj_transvection _ _ (a := i) (b := j) (y := v) rfl,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rfl
  rw [← hL, hP]
  change Matrix.GeneralLinearGroup.swap ℂ i j * _ * (Matrix.GeneralLinearGroup.swap ℂ i j * _) = _
  rw [swap_eq_permutation]
  group

theorem chart_mul_transvection {i j : Fin r} (hj : (j : ℕ) = i + 1) (u y : ℂ) :
    chart i j hj u * Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) y =
      chart i j hj (u + y) := by
  apply Units.ext
  rw [Units.val_mul, chart_val, chart_val, Matrix.mul_assoc]
  congr 1
  exact Matrix.transvection_mul_transvection_same (h := ne_of_val_eq_succ hj) (c := u) (d := y)

/-! ## The character on the chart torus -/

theorem sq_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) : ((t ^ 2 : ℝ) : ℂ) ^ w = (t : ℂ) ^ (2 * w) := by
  have h2 : (0 : ℝ) < t ^ 2 := pow_pos ht 2
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h2.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log h2.le,
    ← Complex.ofReal_log ht.le, Real.log_pow]
  push_cast
  ring_nf

theorem inv_sq_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (((t ^ 2)⁻¹ : ℝ) : ℂ) ^ w = (t : ℂ) ^ (-(2 * w)) := by
  have h2 : (0 : ℝ) < (t ^ 2)⁻¹ := inv_pos.mpr (pow_pos ht 2)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h2.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log h2.le,
    ← Complex.ofReal_log ht.le, Real.log_inv, Real.log_pow]
  push_cast
  ring_nf

theorem kpComplexCharacterFamily_apply (k : Fin r → ℤ) (s : Fin r → ℂ) (c : Fin r) (z : ℂˣ) :
    kpComplexCharacterFamily k s c z = kpComplexCharacter (k c) (s c) z := by
  simp [kpComplexCharacterFamily, c.2]

theorem direction_ne_zero {u : ℂ} (hu : u ≠ 0) : direction u ≠ 0 := by
  have : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hu).ne'
  simp only [direction]
  exact div_ne_zero hu this

/-- The principal series character on `diag(…, -1/u, u, …)`. -/
theorem principalSeriesCharacter_chartTorus (k : Fin r → ℤ) (s : Fin r → ℂ) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) {u : ℂ} (hu : u ≠ 0) :
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s)
        (chartTorus i j (Units.mk0 u hu)) =
      (-1 : ℂ) ^ (k i) * direction u ^ (k j - k i) * (‖u‖ : ℂ) ^ (2 * (s j - s i) - 2) := by
  have hij : i ≠ j := ne_of_val_eq_succ hj
  have ht : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have ha : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd : direction u ≠ 0 := direction_ne_zero hu
  have hjC : ((j : ℕ) : ℂ) = ((i : ℕ) : ℂ) + 1 := by rw [hj]; push_cast; ring
  rw [principalSeriesCharacter, Finset.prod_eq_mul i j hij]
  · simp only [chartTorus, hij.symm, ↓reduceIte, kpComplexCharacterFamily_apply,
      kpComplexCharacter, Complex.finrank_real_complex, Units.val_neg, Units.val_inv_eq_inv_val,
      Units.val_mk0, norm_neg, norm_inv, inv_pow]
    rw [inv_sq_cpow ht, inv_sq_cpow ht, sq_cpow ht, sq_cpow ht]
    have hdir : -u⁻¹ / ((‖u‖⁻¹ : ℝ) : ℂ) = -(direction u)⁻¹ := by
      simp only [direction]
      push_cast
      field_simp
    have hdir' : u / ((‖u‖ : ℝ) : ℂ) = direction u := rfl
    rw [hdir, hdir', neg_eq_neg_one_mul, mul_zpow, inv_zpow', show k j - k i = -k i + k j by ring,
      zpow_add₀ hd]
    rw [show 2 * (s j - s i) - 2 = -(2 * s i) + -(2 * (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))) +
        2 * s j + 2 * (((r : ℂ) - 1) / 2 - ((j : ℕ) : ℂ)) by rw [hjC]; ring,
      Complex.cpow_add _ _ ha, Complex.cpow_add _ _ ha, Complex.cpow_add _ _ ha]
    ring
  · intro c _ hc
    simp only [chartTorus, hc.1, hc.2, ↓reduceIte, kpComplexCharacterFamily_apply,
      kpComplexCharacter]
    simp
  · simp
  · simp

/-- The kernel of the intertwining integral on the chart. -/
theorem kernel_eq_chartTorus (k : Fin r → ℤ) (s : Fin r → ℂ) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) {u : ℂ} (hu : u ≠ 0) :
    (((‖u‖ ^ 4)⁻¹ : ℝ) : ℂ) * (principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s)
        (chartTorus i j (Units.mk0 u hu)))⁻¹ =
      (-1 : ℂ) ^ (k i) * kernel (k i - k j) (s i - s j) u := by
  have ht : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have ha : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h4 : (((‖u‖ ^ 4)⁻¹ : ℝ) : ℂ) = (‖u‖ : ℂ) ^ (-4 : ℂ) := by
    rw [Complex.cpow_neg, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    rfl
  have hneg : ((-1 : ℂ) ^ (k i))⁻¹ = (-1 : ℂ) ^ (k i) := by rw [← inv_zpow, inv_neg_one]
  have hdir : (direction u ^ (k j - k i))⁻¹ = direction u ^ (k i - k j) := by
    rw [← zpow_neg, neg_sub]
  have hpow : ((‖u‖ : ℂ) ^ (2 * (s j - s i) - 2))⁻¹ = (‖u‖ : ℂ) ^ (-(2 * (s j - s i) - 2)) :=
    (Complex.cpow_neg _ _).symm
  rw [principalSeriesCharacter_chartTorus k s hj hu, ComplexRegularizedTate.kernel,
    ite_eq_right_of_eq_false _ _ (eq_false hu), mul_inv, mul_inv, hneg, hdir, hpow, h4]
  rw [show (2 : ℂ) * (s i - s j) - 2 = -4 + -(2 * (s j - s i) - 2) by ring,
    Complex.cpow_add _ _ ha]
  ring

/-! ## The fiber identity -/

/-- The intertwining integral of `τ = (i j)` at `s x(y) g` is the convolution of
`z ↦ f(s x(z) g)` with `(-1)^{kᵢ} K`, `K(u) = (u/|u|)^{kᵢ-kⱼ} |u|^{2(sᵢ-sⱼ)-2}`. -/
theorem intertwiningIntegral_chart_mul (k : Fin r → ℤ) (s : Fin r → ℂ) {i j : Fin r}
    (hj : (j : ℕ) = i + 1) {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hcov : ∀ (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ) (x : Langlands.GeneralLinear r ℂ),
      f (Iwasawa.diagonalUnits a * u.val * x) =
        principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) a * f x)
    (y : ℂ) (g : Langlands.GeneralLinear r ℂ) :
    kpComplexIntertwiningIntegral (Equiv.swap i j) f (chart i j hj y * g) =
      (-1 : ℂ) ^ (k i) *
        ∫ u, kernel (k i - k j) (s i - s j) u * f (chart i j hj (y + u) * g) ∂measure := by
  let _ := rootUnique hj
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (InversionRoot (Equiv.swap i j)) ℂ).symm
      complexStandardMeasure.measure
      (kpComplexCoordinateMeasure (InversionRoot (Equiv.swap i j))) := by
    rw [kpComplexCoordinateMeasure]
    convert (measurePreserving_funUnique complexStandardMeasure.measure
      (InversionRoot (Equiv.swap i j))).symm _
  have hsymm : ∀ v : ℂ, (MeasurableEquiv.funUnique (InversionRoot (Equiv.swap i j)) ℂ).symm v =
      fun _ => v := fun v => by
    funext p
    simp [MeasurableEquiv.funUnique_symm_apply, uniqueElim_const]
  rw [kpComplexIntertwiningIntegral, ← hmp.integral_comp']
  simp only [hsymm]
  rw [complexStandardMeasure_measure]
  have h1 : ∀ v : ℂ, f ((permutation r ℂ (Equiv.swap i j))⁻¹ *
      ((inversionCoordinates (F := ℂ) (Equiv.swap i j)).symm (fun _ => v)).val *
        (chart i j hj y * g)) =
      f (lowerChart i j hj v *
        (Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) y * g)) := by
    intro v
    rw [permutation_swap_inv_mul hj v, ← mul_assoc, chart_mul_chart hj v y, mul_assoc]
  simp only [h1]
  rw [integral_comp_inv (fun v => f (lowerChart i j hj v *
      (Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) y * g))),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ u ∂Langlands.LocalFactor.ComplexTate.measure, u ≠ 0 := by
    have hnull : Langlands.LocalFactor.ComplexTate.measure {0} = 0 := by
      simp [Langlands.LocalFactor.ComplexTate.measure]
    exact compl_mem_ae_iff.mpr hnull
  filter_upwards [hne] with u hu
  have hcu := hcov (chartTorus i j (Units.mk0 u hu)) (chartUnipotent i j hj u)
    (lowerChart i j hj u⁻¹ *
      (Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) y * g))
  rw [← mul_assoc, ← mul_assoc, ← chart_eq_mul i j hj u hu, chart_mul_transvection hj] at hcu
  have hc0 : principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s)
      (chartTorus i j (Units.mk0 u hu)) ≠ 0 := by
    rw [principalSeriesCharacter_chartTorus k s hj hu]
    have ha : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hu).ne'
    refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (zpow_ne_zero _ (direction_ne_zero hu))) ?_
    rw [Complex.cpow_def_of_ne_zero ha]
    exact Complex.exp_ne_zero _
  have hf : f (lowerChart i j hj u⁻¹ *
      (Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) y * g)) =
      (principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s)
        (chartTorus i j (Units.mk0 u hu)))⁻¹ * f (chart i j hj (u + y) * g) := by
    rw [hcu, inv_mul_cancel_left₀ hc0]
  have hk := kernel_eq_chartTorus k s hj hu
  show (((‖u‖ ^ 4)⁻¹ : ℝ) : ℂ) * f (lowerChart i j hj u⁻¹ *
      (Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) y * g)) =
    (-1 : ℂ) ^ (k i) * (kernel (k i - k j) (s i - s j) u * f (chart i j hj (y + u) * g))
  rw [hf, add_comm u y]
  linear_combination f (chart i j hj (y + u) * g) * hk

end Langlands.KazhdanPatterson.SimpleFiber
