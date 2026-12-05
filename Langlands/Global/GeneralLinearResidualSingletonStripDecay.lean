import Langlands.Global.GeneralLinearResidualSingletonWholePlaneShift
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A decay criterion for the whole-plane singleton contour shift

An inverse power of the imaginary Euclidean norm controls the cleared
numerator. Real gaps bound the denominators on the endpoint walls and on
each crossing plane. On a fixed slice the denominators are bounded away
from zero at sufficiently large positive and negative heights.
-/

noncomputable section

open Complex Filter Langlands.Analysis MeasureTheory Set Submodule
open scoped RealInnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ}

/-- Inverse-power decay of a cleared numerator throughout a real strip.
The exponent is greater than the dimension of the imaginary centre space. -/
def HasIntervalCentreStripDecay {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    (b a : ℝ) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) : Prop :=
  ∃ (M p : ℝ), 0 ≤ M ∧ (Module.finrank ℝ (IntervalCentreEuclideanSpace m d) : ℝ) < p ∧
    ∀ w ζ, ζ.re ∈ Icc b a →
      ‖g w ζ‖ ≤ M * (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ (-p)

/-- At an imaginary crossing-plane point, the height in the orthogonal
line coordinates is the imaginary part of the pole on that slice. -/
theorem unitLineCoordinates_symm_snd_eq_singletonPole_im (hm : ∀ i, 0 < m i)
    (x : IntervalCentreSpace m d) {t h : Fin k} (hth : t ≠ h) (hrank : d t = d h)
    {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    (hc : 0 < intervalCentreDifference hm t h u)
    (y : (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ) :
    let w := ((unitLineCoordinates u hu).symm y.val).1
    ((unitLineCoordinates u hu).symm y.val).2 =
      (singletonLinePole hm x t (intervalCentreDifference hm t h u) h w).im := by
  intro w
  let e := unitLineCoordinates u hu
  let p := e.symm y.val
  have hzero := mem_orthogonal_singleton_iff_inner_right.mp y.property
  rw [inner_intervalCentreDifferenceUnitNormal,
    inv_norm_intervalCentreDifferenceNormal hm hth hrank, mul_eq_zero] at hzero
  have hmt : 0 < (m t : ℝ) := by exact_mod_cast hm t
  have hmh : 0 < (m h : ℝ) := by exact_mod_cast hm h
  have hdiff := hzero.resolve_left (by positivity)
  have hy := congrArg (intervalCentreDifference hm t h) (e.apply_symm_apply y.val)
  change intervalCentreDifference hm t h (e p) = intervalCentreDifference hm t h y.val at hy
  rw [unitLineCoordinates_apply, map_add, map_smul, hdiff] at hy
  change intervalCentreDifference hm t h (p.1 : IntervalCentreEuclideanSpace m d) +
    p.2 * intervalCentreDifference hm t h u = 0 at hy
  change p.2 = (singletonLinePole hm x t (intervalCentreDifference hm t h u) h (p.1).val).im
  rw [singletonLinePole_im, eq_div_iff hc.ne']
  linarith

/-- The whole-plane shift for a measurable, sufficiently decaying numerator.
The strip holomorphy hypothesis is imposed on the numerator on almost every slice. -/
theorem integral_singletonPlaneShift_of_decay (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t : Fin k} (ht : m t = 1) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c) (hdir : ∀ h ≠ t, intervalCentreDifference hm t h u = c)
    (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {b a : ℝ} (hba : b ≤ a) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) :
    let q := fun h (w : (ℝ ∙ u)ᗮ) => singletonLinePole hm x t c h w
    let D := fun h (w : (ℝ ∙ u)ᗮ) ζ => singletonLineFactor hm x u t h w ζ
    let F := fun w ζ => g w ζ / ∏ h ∈ S, D h w ζ
    let C := singletonPlaneResidueCoefficient hm x t hu c S g
    ∀ hrank : ∀ h : S, d t = d h,
    (∀ h ∈ S, b < (q h 0).re ∧ (q h 0).re < a) →
    (∀ᵐ w : (ℝ ∙ u)ᗮ, DifferentiableOn ℂ (g w) (Icc b a ×ℂ univ)) →
    Measurable (Function.uncurry g) →
    HasIntervalCentreStripDecay hu b a g →
    I * (∫ y, intervalCentreWallIntegrand hu F a y) -
      I * (∫ y, intervalCentreWallIntegrand hu F b y) =
      (2 * Real.pi : ℂ) * I * (∑ h ∈ S.attach,
        √((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) •
          (∫ y : (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ, C h y)) := by
  intro q D F C hrank hcross hg hgm hdecay
  obtain ⟨M, p, hM, hp, hdecay⟩ := hdecay
  let E := IntervalCentreEuclideanSpace m d
  let e := unitLineCoordinates u hu
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hslope (j : Fin k) (hj : j ∈ S) : intervalCentreDifference hm t j u = c :=
    hdir j (fun eq => htS (eq ▸ hj))
  have hfactor (j : Fin k) (hj : j ∈ S) (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) :
      D j w ζ = (c : ℂ) * (ζ - q j w) :=
    singletonLineFactor_eq_mul_sub hm x u ht hc.ne' (hslope j hj) w ζ
  have hqre (j : Fin k) (w : (ℝ ∙ u)ᗮ) : (q j w).re = (q j 0).re := by
    simp only [q, singletonLinePole_re]
  have hqinj : Set.InjOn (fun j => (q j 0).re) S := by
    intro i hi j hj hij
    apply singletonLinePole_injOn_of_close hm x t hc.ne' S hsep hclose 0 hi hj
    exact Complex.ext hij (by simp [singletonLinePole_im])
  have hqmeas (j : Fin k) : Measurable (q j) := by
    unfold q singletonLinePole
    fun_prop
  have hquotMeas (T : Finset (Fin k)) (hTS : T ⊆ S) :
      Measurable (fun z : (ℝ ∙ u)ᗮ × ℂ => g z.1 z.2 / ∏ j ∈ T, D j z.1 z.2) := by
    refine hgm.div (Finset.measurable_prod _ fun j hj => ?_)
    simp only [hfactor j (hTS hj)]
    exact measurable_const.mul (measurable_snd.sub ((hqmeas j).comp measurable_fst))
  have hemeas : Measurable e.symm := e.symm.toContinuousLinearEquiv.continuous.measurable
  have hquotBound (T : Finset (Fin k)) (hTS : T ⊆ S) (L : Fin k → ℝ)
      (hL : ∀ j ∈ T, 0 < L j) (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) (hζ : ζ.re ∈ Icc b a)
      (hgap : ∀ j ∈ T, L j ≤ ‖ζ - q j w‖) :
      ‖g w ζ / ∏ j ∈ T, D j w ζ‖ ≤
        (M / ∏ j ∈ T, c * L j) * (1 + ‖e (w, ζ.im)‖) ^ (-p) := by
    have hpos : 0 < ∏ j ∈ T, c * L j := Finset.prod_pos fun j hj => mul_pos hc (hL j hj)
    have hdenom : (∏ j ∈ T, c * L j) ≤ ‖∏ j ∈ T, D j w ζ‖ := by
      rw [Complex.norm_prod]
      apply Finset.prod_le_prod₀ (fun j hj => mul_nonneg hc.le (hL j hj).le)
      intro j hj
      rw [hfactor j (hTS hj), norm_mul, Complex.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (hgap j hj) hc.le
    rw [norm_div]
    exact (div_le_div₀ (by positivity) (hdecay w ζ hζ) hpos hdenom).trans_eq (by ring)
  have hrealGap (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) (j : Fin k) :
      |ζ.re - (q j 0).re| ≤ ‖ζ - q j w‖ := by
    simpa only [sub_re, hqre j w] using abs_re_le_norm (ζ - q j w)
  have hwall (r : ℝ) (hr : r ∈ Icc b a) (hrS : ∀ j ∈ S, r ≠ (q j 0).re) :
      Integrable (intervalCentreWallIntegrand hu F r) := by
    let L (j : Fin k) := |r - (q j 0).re|
    have hmap : Measurable (fun y : E => ((e.symm y).1, (r : ℂ) + (e.symm y).2 * I)) :=
      (measurable_fst.comp hemeas).prodMk (by fun_prop)
    refine ((integrable_one_add_norm (μ := volume (α := E)) hp).const_mul
      (M / ∏ j ∈ S, c * L j)).mono'
      (((hquotMeas S Subset.rfl).comp hmap).aestronglyMeasurable) ?_
    filter_upwards with y
    let v := e.symm y
    let ζ : ℂ := r + v.2 * I
    have hζre : ζ.re = r := by simp [ζ]
    have hζim : ζ.im = v.2 := by simp [ζ]
    have hbound := hquotBound S Subset.rfl L
      (fun j hj => abs_pos.mpr (sub_ne_zero.mpr (hrS j hj))) v.1 ζ (hζre.symm ▸ hr)
      (fun j _ => by simpa only [hζre] using hrealGap v.1 ζ j)
    rw [hζim, show e (v.1, v.2) = y from e.apply_symm_apply y] at hbound
    exact hbound
  have hplane (h : S) : Integrable (fun y : (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ =>
      C h y) := by
    let V : Submodule ℝ E := (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ
    let L (j : Fin k) := |(q h 0).re - (q j 0).re|
    have hne : t ≠ h.val := fun eq => htS (eq ▸ h.property)
    have hpos : 0 < intervalCentreDifference hm t h u := (hslope h h.property).symm ▸ hc
    have hpV : (Module.finrank ℝ V : ℝ) < p :=
      (Nat.cast_le.mpr (Submodule.finrank_le V)).trans_lt hp
    have hw : Measurable (fun y : (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ =>
        (e.symm y.val).1) :=
      (measurable_fst.comp hemeas).comp continuous_subtype_val.measurable
    have hmajorant : Integrable (fun y : V => (1 + ‖y‖) ^ (-p)) := by
      exact @integrable_one_add_norm V _ (Submodule.normedSpace (𝕜 := ℝ) V)
        _ _ _ _ _ p hpV
    refine (hmajorant.const_mul (M / ∏ j ∈ S.erase h, c * L j)).mono'
      (((hquotMeas (S.erase h) (Finset.erase_subset _ _)).comp
        (hw.prodMk ((hqmeas h).comp hw))).aestronglyMeasurable) ?_
    filter_upwards with y
    let v := e.symm y.val
    have hv : v.2 = (q h v.1).im := by
      simpa only [v, e, q, hslope h h.property] using
        unitLineCoordinates_symm_snd_eq_singletonPole_im hm x hne (hrank h) hu hpos y
    have hL (j : Fin k) (hj : j ∈ S.erase h) : 0 < L j := by
      obtain ⟨hjh, hjS⟩ := Finset.mem_erase.mp hj
      exact abs_pos.mpr (sub_ne_zero.mpr (fun eq => hjh (hqinj h.property hjS eq).symm))
    have hz : (q h v.1).re ∈ Icc b a := by
      rw [hqre]
      exact ⟨(hcross h h.property).1.le, (hcross h h.property).2.le⟩
    have hbound := hquotBound (S.erase h) (Finset.erase_subset _ _) L hL v.1 (q h v.1) hz
      (fun j _ => by simpa only [hqre] using hrealGap v.1 (q h v.1) j)
    rw [← hv, show e (v.1, v.2) = y.val from e.apply_symm_apply y.val] at hbound
    exact hbound
  have hhoriz (w : (ℝ ∙ u)ᗮ) (hgt : ℝ → ℝ) (hhgt : ∀ T, 0 ≤ T → |hgt T| = T) :
      Tendsto (fun T => horizontalSegmentIntegral (F w) b a (hgt T)) atTop (𝓝 0) := by
    have htail : Tendsto (fun T : ℝ => (1 + T) ^ (-p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp0).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    let K := M / ∏ _j ∈ S, c
    have hK : 0 ≤ K := div_nonneg hM (Finset.prod_nonneg fun _ _ => hc.le)
    refine tendsto_horizontalIntegral_zero hgt (ε := fun T => K * (1 + T) ^ (-p))
      (by simpa using htail.const_mul K) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), (eventually_all_finset S).2
      (fun j _ => eventually_ge_atTop (|(q j w).im| + 1))] with T hT hfar r hr
    let ζ : ℂ := r + hgt T * I
    have hζre : ζ.re = r := by simp [ζ]
    have hζim : ζ.im = hgt T := by simp [ζ]
    have hz : ζ.re ∈ Icc b a := by simpa only [hζre, min_eq_left hba, max_eq_right hba] using hr
    have hgap (j : Fin k) (hj : j ∈ S) : 1 ≤ ‖ζ - q j w‖ := by
      have htri := abs_add_le (hgt T - (q j w).im) (q j w).im
      rw [sub_add_cancel, hhgt T hT] at htri
      have habs : 1 ≤ |hgt T - (q j w).im| := by linarith [hfar j hj]
      exact habs.trans (by simpa only [sub_im, hζim] using abs_im_le_norm (ζ - q j w))
    have hheight : T ≤ ‖e (w, ζ.im)‖ := by
      have hinner : ⟪u, e (w, ζ.im)⟫ = ζ.im := by
        change (e.symm (e (w, ζ.im))).2 = ζ.im
        rw [LinearEquiv.symm_apply_apply]
      have hnorm := abs_real_inner_le_norm u (e (w, ζ.im))
      rw [hinner, hζim, hhgt T hT, hu, one_mul] at hnorm
      simpa only [hζim] using hnorm
    have hbound := hquotBound S Subset.rfl (fun _ => 1) (fun _ _ => zero_lt_one) w ζ hz hgap
    have hpower : (1 + ‖e (w, ζ.im)‖) ^ (-p) ≤ (1 + T) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hp0.le)
    simp only [mul_one] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left hpower hK)
  refine integral_singletonPlaneShift hm x ht hu hc hdir S htS hsep hclose hba g hrank hcross hg
    (hwall a ⟨hba, le_rfl⟩ fun j hj => (hcross j hj).2.ne')
    (hwall b ⟨le_rfl, hba⟩ fun j hj => (hcross j hj).1.ne) ?_ hplane
  exact ae_of_all _ fun w =>
    ⟨hhoriz w (fun T => -T) (fun T hT => by simp [abs_of_nonneg hT]),
      hhoriz w id (fun T hT => abs_of_nonneg hT)⟩

end Langlands.Global.GeneralLinearResidual
