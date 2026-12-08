import Langlands.Shimura.Unitary.HarrisBallSiegelMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Logarithmic height and normalized horospherical coordinates -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)

/-- In the Siegel domain, use half the logarithm of the height and normalize
the imaginary and transverse coordinates by twice the height and by its
square root, respectively. -/
def harrisSiegelLogarithmicCoordinates (w : V) : ℝ × (ℝ × W) :=
  let h := harrisSiegelHeight w
  (Real.log h / 2, (w 0).im / (2 * h), (Real.sqrt h)⁻¹ • (fun i => w i.succ))

theorem measurable_harrisSiegelLogarithmicCoordinates :
    Measurable (harrisSiegelLogarithmicCoordinates (n := n)) := by
  unfold harrisSiegelLogarithmicCoordinates
  exact ((Real.measurable_log.comp harrisSiegelHeight_continuous.measurable).div_const _).prodMk
    (((Complex.continuous_im.comp (continuous_apply _)).measurable.div
      (harrisSiegelHeight_continuous.measurable.const_mul _)).prodMk
      ((Real.continuous_sqrt.measurable.comp harrisSiegelHeight_continuous.measurable).inv.smul
        (Measurable.of_eval fun i => measurable_pi_apply i.succ)))

private def realCoordinates (w : V) : ℝ × (ℝ × W) :=
  ((w 0).re, (w 0).im, fun i => w i.succ)

private theorem measurePreserving_realCoordinates :
    MeasurePreserving (realCoordinates (n := n)) := by
  let first := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hfirst : MeasurePreserving first := volume_preserving_piFinSuccAbove _ 0
  have hsecond : MeasurePreserving (Prod.map Complex.measurableEquivRealProd (id : W → W)) :=
    Complex.volume_preserving_equiv_real_prod.prod (MeasurePreserving.id volume)
  have h := volume_preserving_prodAssoc.comp (hsecond.comp hfirst)
  convert h using 1
  funext w
  simp [Function.comp_def, realCoordinates, first, MeasurableEquiv.piFinSuccAbove]
  rfl

private def subtractTransverseNorm (p : ℝ × (ℝ × W)) : ℝ × (ℝ × W) :=
  (p.1 - harrisBallNormSq p.2.2, p.2)

private theorem measurePreserving_subtractTransverseNorm :
    MeasurePreserving (subtractTransverseNorm (n := n)) := by
  let μ : Measure (ℝ × W) := volume
  let ν : Measure ℝ := volume
  let g (p : ℝ × W) (x : ℝ) := x - harrisBallNormSq p.2
  have hg : Measurable (Function.uncurry g) :=
    measurable_snd.sub (continuous_harrisBallNormSq.measurable.comp (measurable_snd.comp measurable_fst))
  have hpres : MeasurePreserving (fun p : (ℝ × W) × ℝ => (p.1, g p.1 p.2))
      (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product hg (ae_of_all _ fun p => by
      simpa only [g, sub_eq_add_neg] using (measurePreserving_add_right ν (-harrisBallNormSq p.2)).map_eq)
  exact measurePreserving_swap.comp (hpres.comp measurePreserving_swap)

private def boundaryCoordinates (w : V) : ℝ × (ℝ × W) :=
  (harrisSiegelHeight w, (w 0).im, fun i => w i.succ)

private theorem measurePreserving_boundaryCoordinates :
    MeasurePreserving (boundaryCoordinates (n := n)) :=
  measurePreserving_subtractTransverseNorm.comp measurePreserving_realCoordinates

private theorem map_boundaryCoordinates_siegel :
    Measure.map (boundaryCoordinates (n := n)) (volume.restrict (harrisSiegelSet n)) =
      ((volume : Measure ℝ).restrict (Ioi 0)).prod volume := by
  have hp := measurePreserving_boundaryCoordinates (n := n)
  rw [show harrisSiegelSet n = boundaryCoordinates ⁻¹' (Ioi 0 ×ˢ (univ : Set (ℝ × W))) by
      ext w
      simp [harrisSiegelSet, boundaryCoordinates],
    ← Measure.restrict_map hp.measurable (measurableSet_Ioi.prod MeasurableSet.univ),
    hp.map_eq, volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem lintegral_normalize_siegel {h : ℝ} (hh : 0 < h) {f : ℝ × (ℝ × W) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p : ℝ × W, f (Real.log h / 2, p.1 / (2 * h), (Real.sqrt h)⁻¹ • p.2)) =
      ENNReal.ofReal (2 * h ^ (n + 1)) * ∫⁻ p : ℝ × W, f (Real.log h / 2, p) := by
  let L : ℝ → ℝ := ((2 * h)⁻¹ • ·)
  let M : W → W := ((Real.sqrt h)⁻¹ • ·)
  have hL : Measurable L := measurable_const_smul _
  have hM : Measurable M := measurable_const_smul _
  have hpos : 0 < 2 * h := mul_pos (by norm_num) hh
  have hsqrt := Real.sqrt_pos.mpr hh
  let F : ℝ × W → ℝ≥0∞ := fun p => f (Real.log h / 2, p)
  have hF : Measurable F := hf.comp (measurable_const.prodMk measurable_id)
  simp_rw [show ∀ x : ℝ, x / (2 * h) = L x by intro x; exact div_eq_inv_mul _ _]
  change (∫⁻ p : ℝ × W, F (Prod.map L M p)) = _
  rw [← lintegral_map hF (hL.prodMap hM), volume_eq_prod, ← Measure.map_prod_map _ _ hL hM]
  have hmapL : Measure.map L volume = ENNReal.ofReal (2 * h) • volume := by
    unfold L
    rw [map_addHaar_smul volume (inv_ne_zero hpos.ne'), Module.finrank_self, pow_one, inv_inv,
      abs_of_pos hpos]
  have hmapM : Measure.map M volume = ENNReal.ofReal (h ^ n) • volume := by
    have hdim : Module.finrank ℝ W = 2 * n := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex, mul_comm]
    unfold M
    rw [map_addHaar_smul volume (inv_ne_zero hsqrt.ne'), hdim, inv_pow, inv_inv,
      pow_mul, Real.sq_sqrt hh.le, abs_of_nonneg (pow_nonneg hh.le _)]
  rw [hmapL, hmapM, Measure.prod_smul_left, Measure.prod_smul_right,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hpos.le, mul_assoc, ← pow_succ']

private theorem lintegral_halfLog (A : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (2 / h) * A (Real.log h / 2)) =
      4 * ∫⁻ s, A s := by
  let E (s : ℝ) := Real.exp (2 * s)
  have hd (s : ℝ) : HasDerivWithinAt E (Real.exp (2 * s) * 2) univ s := by
    change HasDerivWithinAt (Real.exp ∘ fun x : ℝ => (2 : ℝ) * x) (Real.exp (2 * s) * 2) univ s
    have hinner : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact ((Real.hasDerivAt_exp (2 * s)).comp s hinner).hasDerivWithinAt
  have hinj : Injective E := fun x y h => by
    have hxy := Real.exp_injective h
    linarith
  have himg : E '' univ = Ioi (0 : ℝ) := by
    ext h
    constructor
    · rintro ⟨s, _, rfl⟩
      exact Real.exp_pos _
    · intro hh
      refine ⟨Real.log h / 2, mem_univ _, ?_⟩
      change Real.exp (2 * (Real.log h / 2)) = h
      rw [show 2 * (Real.log h / 2) = Real.log h by ring, Real.exp_log hh]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun s _ => hd s) hinj.injOn,
    ← lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ⊤), Measure.restrict_univ]
  apply lintegral_congr
  intro s
  have hp : 0 < E s := Real.exp_pos _
  change ENNReal.ofReal |E s * 2| * (ENNReal.ofReal (2 / E s) * A (Real.log (E s) / 2)) = _
  have hlog : Real.log (E s) / 2 = s := by unfold E; rw [Real.log_exp]; ring
  rw [hlog, abs_of_pos (mul_pos hp (by norm_num)), ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg hp.le (by norm_num))]
  have heq : E s * 2 * (2 / E s) = 4 := by field_simp [hp.ne']; ring
  rw [heq]
  norm_num

/-- The Siegel density in logarithmic height and normalized transverse
coordinates is four times product Lebesgue measure. -/
def HarrisSiegelLogarithmicMeasureStatement : Prop :=
  ∀ (n : ℕ) (f : ℝ × (ℝ × (Fin n → ℂ)) → ℝ≥0∞), Measurable f →
    (∫⁻ w in harrisSiegelSet n, ENNReal.ofReal ((harrisSiegelHeight w)⁻¹ ^ (n + 2)) *
      f (harrisSiegelLogarithmicCoordinates w)) =
      4 * ∫⁻ p, f p

theorem harrisSiegelLogarithmicMeasure : HarrisSiegelLogarithmicMeasureStatement := by
  intro n f hf
  let g (p : ℝ × (ℝ × (Fin n → ℂ))) :=
    ENNReal.ofReal (p.1⁻¹ ^ (n + 2)) *
      f (Real.log p.1 / 2, p.2.1 / (2 * p.1), (Real.sqrt p.1)⁻¹ • p.2.2)
  have hg : Measurable g := by unfold g; fun_prop
  change (∫⁻ w in harrisSiegelSet n, g (boundaryCoordinates w)) = _
  rw [← lintegral_map hg measurePreserving_boundaryCoordinates.measurable,
    map_boundaryCoordinates_siegel, lintegral_prod g hg.aemeasurable]
  rw [volume_eq_prod ℝ (ℝ × (Fin n → ℂ)), lintegral_prod f hf.aemeasurable]
  let A (s : ℝ) := ∫⁻ p : ℝ × (Fin n → ℂ), f (s, p)
  refine (setLIntegral_congr_fun measurableSet_Ioi (g := fun h =>
    ENNReal.ofReal (2 / h) * A (Real.log h / 2)) fun h hh => ?_).trans (lintegral_halfLog A)
  change 0 < h at hh
  dsimp only [g]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_normalize_siegel hh hf,
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hh.le) _)]
  congr 2
  rw [pow_succ h⁻¹ (n + 1), inv_pow]
  field_simp [hh.ne']

end Langlands.Shimura
