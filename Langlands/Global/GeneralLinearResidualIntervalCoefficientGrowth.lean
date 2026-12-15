import Langlands.Global.GeneralLinearResidualDatumStripDecay
import Langlands.Global.GeneralLinearResidualIntervalPoleEntry

/-! # Bounds for unweighted coefficients after a singleton shift -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual

/-- Measurability and polynomial growth in the imaginary plane coordinates. -/
def IsPolynomiallyBoundedCoefficient {V : Type} [NormedAddCommGroup V] [MeasurableSpace V]
    (g : V → ℂ) : Prop :=
  Measurable g ∧ ∃ (M : ℝ) (N : ℕ), 0 ≤ M ∧ ∀ y, ‖g y‖ ≤ M * (1 + ‖y‖) ^ N

theorem IsPolynomiallyBoundedCoefficient.pullback {V W : Type} [NormedAddCommGroup V]
    [MeasurableSpace V] [NormedAddCommGroup W] [MeasurableSpace W]
    {g : V → ℂ} (hg : IsPolynomiallyBoundedCoefficient g) (J : W → V)
    (hm : Measurable J) (hn : ∀ v, ‖J v‖ = ‖v‖) :
    IsPolynomiallyBoundedCoefficient (fun v => g (J v)) := by
  obtain ⟨h, M, N, hM, hb⟩ := hg
  exact ⟨h.comp hm, M, N, hM, fun v => by simpa only [hn] using hb (J v)⟩

variable {k : ℕ} {m d : Fin k → ℕ} (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t : Fin k} (ht : m t = 1) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c) (hdir : ∀ j ≠ t, intervalCentreDifference hm t j u = c)
    {b a : ℝ} {g : (ℝ ∙ u)ᗮ → ℂ → ℂ} (hgm : Measurable (Function.uncurry g))
    (hg : HasIntervalCentreStripGrowth hu b a g)
include ht hc hdir hgm hg

theorem polynomial_wallCoefficient (S : Finset (Fin k)) (htS : t ∉ S)
    {s : ℝ} (hs : s ∈ Icc b a) (hgap : ∀ j ∈ S, s ≠ (singletonLinePole hm x t c j 0).re) :
    IsPolynomiallyBoundedCoefficient (intervalCentreWallIntegrand hu
      (fun w ζ => g w ζ / ∏ j ∈ S, singletonLineFactor hm x u t j w ζ) s) := by
  let E := IntervalCentreEuclideanSpace m d
  let e := unitLineCoordinates u hu
  let q (j : Fin k) (w : (ℝ ∙ u)ᗮ) := singletonLinePole hm x t c j w
  let L (j : Fin k) := |s - (q j 0).re|
  have hL (j : Fin k) (hj : j ∈ S) : 0 < L j := abs_pos.mpr (sub_ne_zero.mpr (hgap j hj))
  have hfactor (j : Fin k) (hj : j ∈ S) (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) :
      singletonLineFactor hm x u t j w ζ = (c : ℂ) * (ζ - q j w) :=
    singletonLineFactor_eq_mul_sub hm x u ht hc.ne' (hdir j (fun eq => htS (eq ▸ hj))) w ζ
  have he : Measurable e.symm := e.symm.toContinuousLinearEquiv.continuous.measurable
  have hmap : Measurable (fun y : E => ((e.symm y).1, (s : ℂ) + (e.symm y).2 * I)) :=
    (measurable_fst.comp he).prodMk (by fun_prop)
  have hmeas : Measurable (fun z : (ℝ ∙ u)ᗮ × ℂ => g z.1 z.2 /
      ∏ j ∈ S, singletonLineFactor hm x u t j z.1 z.2) := by
    refine hgm.div (Finset.measurable_prod _ fun j hj => ?_)
    simp only [hfactor j hj]
    unfold q singletonLinePole
    fun_prop
  obtain ⟨M, N, hM, h⟩ := hg
  have hpos : 0 < ∏ j ∈ S, c * L j := Finset.prod_pos fun j hj => mul_pos hc (hL j hj)
  refine ⟨hmeas.comp hmap, M / ∏ j ∈ S, c * L j, N, div_nonneg hM hpos.le, fun y => ?_⟩
  let v := e.symm y
  let ζ : ℂ := s + v.2 * I
  have hζre : ζ.re = s := by simp [ζ]
  have hζim : ζ.im = v.2 := by simp [ζ]
  have hdenom : (∏ j ∈ S, c * L j) ≤ ‖∏ j ∈ S, singletonLineFactor hm x u t j v.1 ζ‖ := by
    rw [Complex.norm_prod]
    apply Finset.prod_le_prod₀ (fun j hj => mul_nonneg hc.le (hL j hj).le)
    intro j hj
    rw [hfactor j hj, norm_mul, Complex.norm_of_nonneg hc.le]
    apply mul_le_mul_of_nonneg_left _ hc.le
    simpa only [L, q, sub_re, hζre, singletonLinePole_re] using abs_re_le_norm (ζ - q j v.1)
  have hb := h v.1 ζ (hζre.symm ▸ hs)
  rw [hζim, show unitLineCoordinates u hu (v.1, v.2) = y from e.apply_symm_apply y] at hb
  change ‖g v.1 ζ / ∏ j ∈ S, singletonLineFactor hm x u t j v.1 ζ‖ ≤ _
  rw [norm_div]
  exact (div_le_div₀ (by positivity) hb hpos hdenom).trans_eq (by ring)

theorem polynomial_planeResidue (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {h : Fin k} (hh : h ∈ S) (hrank : d t = d h) (hs : (singletonLinePole hm x t c h 0).re ∈ Icc b a) :
    IsPolynomiallyBoundedCoefficient (fun v : (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ =>
      singletonPlaneResidueCoefficient hm x t hu c S g h v) := by
  let s := (singletonLinePole hm x t c h 0).re
  have hgap (j : Fin k) (hj : j ∈ S.erase h) : s ≠ (singletonLinePole hm x t c j 0).re := by
    obtain ⟨hjh, hjS⟩ := Finset.mem_erase.mp hj
    intro he
    exact hjh (singletonLinePole_injOn_of_close hm x t hc.ne' S hsep hclose 0 hh hjS
      (Complex.ext he (by simp [singletonLinePole_im]))).symm
  have hw := polynomial_wallCoefficient hm x ht hu hc hdir hgm hg (S.erase h)
    (fun hmem => htS (Finset.erase_subset _ _ hmem)) hs hgap
  let V := (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ
  have hp := hw.pullback (fun v : V => v.val) continuous_subtype_val.measurable (fun _ => rfl)
  have hth : t ≠ h := fun he => htS (he ▸ hh)
  have hpos : 0 < intervalCentreDifference hm t h u := (hdir h hth.symm).symm ▸ hc
  convert hp using 1
  funext v
  let p := (unitLineCoordinates u hu).symm v.val
  have hi : p.2 = (singletonLinePole hm x t c h p.1).im := by
    simpa only [p, hdir h hth.symm] using
      unitLineCoordinates_symm_snd_eq_singletonPole_im hm x hth hrank hu hpos v
  have hz : singletonLinePole hm x t c h p.1 = (s : ℂ) + p.2 * I := by
    apply Complex.ext
    · simp [s, singletonLinePole_re]
    · simpa using hi.symm
  exact congrArg (fun ζ => g p.1 ζ / ∏ j ∈ S.erase h, singletonLineFactor hm x u t j p.1 ζ) hz

end Langlands.Global.GeneralLinearResidual
