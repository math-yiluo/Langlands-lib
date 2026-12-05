import Langlands.Analysis.LinearGraphBallBoundary
import Langlands.Analysis.UnitLineOrthogonalCoordinates
import Langlands.Global.GeneralLinearResidualIntervalCentreGeometry
import Langlands.Global.GeneralLinearResidualSingletonCrossings

/-!
# A truncated contour shift of a singleton

In the Euclidean space of interval-centre translations, choose a unit direction
that changes the distinguished centre relative to all the others. The factors
for crossings with the first block of a later interval have a common positive
slope. Their poles are distinct on each slice and avoid its horizontal edges
almost everywhere. The closed-ball shift then follows from the one-variable
residue formula in orthogonal coordinates.
-/

noncomputable section

open Complex Filter Langlands.Analysis MeasureTheory Metric Set Submodule

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ}

/-- The centre at `t` minus the centre at `h`, as a continuous linear form on
the Euclidean space of centre translations. -/
def intervalCentreDifference (hm : ∀ i, 0 < m i) (t h : Fin k) :
    IntervalCentreEuclideanSpace m d →L[ℝ] ℝ :=
  let coordinate (i : Fin k) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i
  LinearMap.toContinuousLinearMap
    (((coordinate t - coordinate h).comp
      (IntervalCentreSpace m d).subtype).comp (intervalCentreEuclideanEquiv m d hm).symm.toLinearMap)

theorem intervalCentreDifference_apply (hm : ∀ i, 0 < m i) (t h : Fin k)
    (w : IntervalCentreEuclideanSpace m d) :
    intervalCentreDifference hm t h w =
      ((intervalCentreEuclideanEquiv m d hm).symm w).val t -
        ((intervalCentreEuclideanEquiv m d hm).symm w).val h := rfl

/-- The interval centres on the complex line `x + i w + ζ u`, using the
Euclidean centre coordinates for its displacement vectors. -/
def intervalCentreLine (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (u w : IntervalCentreEuclideanSpace m d) (ζ : ℂ) (i : Fin k) : ℂ :=
  (x.val i : ℂ) + ((intervalCentreEuclideanEquiv m d hm).symm w).val i * I +
    ζ * ((intervalCentreEuclideanEquiv m d hm).symm u).val i

/-- The first block parameter of `t` minus that of `h` minus one on the
complex line of interval centres. For a singleton `t` its first block has
centre `t` itself as parameter. -/
def singletonLineFactor (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (u : IntervalCentreEuclideanSpace m d) (t h : Fin k)
    (w : IntervalCentreEuclideanSpace m d) (ζ : ℂ) : ℂ :=
  intervalCentreLine hm x u w ζ t + (intervalExponent (m t) ⟨0, hm t⟩ : ℂ) -
    (intervalCentreLine hm x u w ζ h + (intervalExponent (m h) ⟨0, hm h⟩ : ℂ)) - 1

/-- The root of the singleton crossing factor on the complex line when its
real slope is `c ≠ 0`. Its imaginary part comes from the transverse difference. -/
def singletonLinePole (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (t : Fin k) (c : ℝ) (h : Fin k) (w : IntervalCentreEuclideanSpace m d) : ℂ :=
  (((((m h : ℝ) + 1) / 2 - (x.val t - x.val h) : ℝ) : ℂ) -
    intervalCentreDifference hm t h w * I) / c

theorem singletonLinePole_re (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (t : Fin k) (c : ℝ) (h : Fin k) (w : IntervalCentreEuclideanSpace m d) :
    (singletonLinePole hm x t c h w).re = (((m h : ℝ) + 1) / 2 - (x.val t - x.val h)) / c := by
  simp [singletonLinePole]

theorem singletonLinePole_im (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (t : Fin k) (c : ℝ) (h : Fin k) (w : IntervalCentreEuclideanSpace m d) :
    (singletonLinePole hm x t c h w).im = -intervalCentreDifference hm t h w / c := by
  simp [singletonLinePole]

/-- On each line the crossing factor is its slope times the monic linear
factor at the indicated root. -/
theorem singletonLineFactor_eq_mul_sub (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (u : IntervalCentreEuclideanSpace m d) {t h : Fin k} (ht : m t = 1) {c : ℝ} (hc : c ≠ 0)
    (hdir : intervalCentreDifference hm t h u = c)
    (w : IntervalCentreEuclideanSpace m d) (ζ : ℂ) :
    singletonLineFactor hm x u t h w ζ = (c : ℂ) * (ζ - singletonLinePole hm x t c h w) := by
  have ht0 : intervalExponent (m t) ⟨0, hm t⟩ = 0 := by
    simp [intervalExponent, ht]
  have hh0 : (intervalExponent (m h) ⟨0, hm h⟩ : ℂ) + 1 = (((m h : ℝ) + 1) / 2 : ℝ) := by
    have hreal : intervalExponent (m h) ⟨0, hm h⟩ + 1 = ((m h : ℝ) + 1) / 2 := by
      simp [intervalExponent]
    exact_mod_cast hreal
  have hdir' : (((intervalCentreEuclideanEquiv m d hm).symm u).val t : ℂ) -
      ((intervalCentreEuclideanEquiv m d hm).symm u).val h = (c : ℂ) := by
    exact_mod_cast (intervalCentreDifference_apply hm t h u).symm.trans hdir
  unfold singletonLineFactor singletonLinePole
  rw [ht0, mul_sub, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hc)]
  simp only [intervalCentreLine, intervalCentreDifference_apply, ofReal_zero, add_zero, ofReal_sub]
  linear_combination ζ * hdir' - hh0

/-- Distinct sufficiently close real centres give distinct crossing
abscissae, so the poles remain distinct at every transverse vector. -/
theorem singletonLinePole_injOn_of_close (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (t : Fin k) {c : ℝ} (hc : c ≠ 0) (S : Set (Fin k))
    (hsep : S.InjOn x.val) (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    (w : IntervalCentreEuclideanSpace m d) :
    S.InjOn (fun h => singletonLinePole hm x t c h w) := by
  have hinj := singletonCrossing_injOn_of_close_re m (fun h => (x.val h : ℂ)) S
    (by simpa only [ofReal_re] using hsep) (by simpa only [ofReal_re] using hclose)
  intro i hi j hj hij
  have hre := congrArg Complex.re hij
  rw [singletonLinePole_re, singletonLinePole_re, div_left_inj' hc] at hre
  apply hinj hi hj
  apply Complex.ext
  · simp only [singletonCrossing, add_re, div_ofNat_re, natCast_re, one_re, ofReal_re]
    linarith
  · simp [singletonCrossing]

/-- Shift the singleton contour across the open strip `b < re ζ < a`, truncated
at imaginary radius `R`. The numerator is holomorphic on almost every slice
rectangle. None of the candidate factors indexed by `S` has a root on the
vertical walls. The difference of vertical integrals equals the integral of
the crossed residue coefficients and the top minus bottom horizontal integrals.
Each coefficient has the original remaining factors and one factor of the
slope in its denominator. -/
theorem setIntegral_singletonBallShift (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t : Fin k} (ht : m t = 1) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c)
    (hdir : ∀ h ≠ t, intervalCentreDifference hm t h u = c)
    (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {R : ℝ} (hR : 0 < R) {b a : ℝ} (hba : b ≤ a) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) :
    let q := fun h (w : (ℝ ∙ u)ᗮ) =>
      singletonLinePole hm x t c h (w : IntervalCentreEuclideanSpace m d)
    let P := S.filter fun h => b < (q h 0).re ∧ (q h 0).re < a
    let D := fun h (w : (ℝ ∙ u)ᗮ) ζ =>
      singletonLineFactor hm x u t h (w : IntervalCentreEuclideanSpace m d) ζ
    let F := fun w ζ => g w ζ / ∏ h ∈ S, D h w ζ
    let H := fun w : (ℝ ∙ u)ᗮ => √(R ^ 2 - ‖w‖ ^ 2)
    (∀ h ∈ S, (q h 0).re ≠ b ∧ (q h 0).re ≠ a) →
    (∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      DifferentiableOn ℂ (g w) (Icc b a ×ℂ Icc (-H w) (H w))) →
    IntegrableOn (fun y => F ((unitLineCoordinates u hu).symm y).1
      (a + ((unitLineCoordinates u hu).symm y).2 * I)) (closedBall 0 R) →
    IntegrableOn (fun y => F ((unitLineCoordinates u hu).symm y).1
      (b + ((unitLineCoordinates u hu).symm y).2 * I)) (closedBall 0 R) →
    IntegrableOn (fun w => horizontalSegmentIntegral (F w) b a (H w)) (closedBall 0 R) →
    IntegrableOn (fun w => horizontalSegmentIntegral (F w) b a (-H w)) (closedBall 0 R) →
    I * (∫ y in closedBall (0 : IntervalCentreEuclideanSpace m d) R,
          F ((unitLineCoordinates u hu).symm y).1 (a + ((unitLineCoordinates u hu).symm y).2 * I)) -
        I * (∫ y in closedBall (0 : IntervalCentreEuclideanSpace m d) R,
          F ((unitLineCoordinates u hu).symm y).1 (b + ((unitLineCoordinates u hu).symm y).2 * I)) =
      (2 * Real.pi : ℂ) * I * (∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R,
        ∑ h ∈ P with -H w < (q h w).im ∧ (q h w).im < H w,
          g w (q h w) / ((c : ℂ) * ∏ j ∈ S.erase h, D j w (q h w))) +
        ((∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R, horizontalSegmentIntegral (F w) b a (H w)) -
          ∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R, horizontalSegmentIntegral (F w) b a (-H w)) := by
  intro q P D F H hwalls hg ha hb htop hbot
  have hPS : P ⊆ S := Finset.filter_subset _ _
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hre (h : Fin k) (w : (ℝ ∙ u)ᗮ) : (q h w).re = (q h 0).re := by
    simp only [q, singletonLinePole_re]
  have hfactor (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) (h : Fin k) (hh : h ∈ S) :
      D h w ζ = (c : ℂ) * (ζ - q h w) :=
    singletonLineFactor_eq_mul_sub hm x u ht hc.ne' (hdir h (fun he => htS (he ▸ hh))) w ζ
  have hprod (T : Finset (Fin k)) (hTS : T ⊆ S) (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) :
      (∏ h ∈ T, D h w ζ) = (∏ _h ∈ T, (c : ℂ)) * ∏ h ∈ T, (ζ - q h w) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h hh => hfactor w ζ h (hTS hh)
  let C : ℂ := ∏ _h ∈ P, (c : ℂ)
  let A (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) : ℂ := ∏ h ∈ S \ P, D h w ζ
  let G (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) : ℂ := g w ζ / (C * A w ζ)
  have hF (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) : G w ζ / (∏ h ∈ P, (ζ - q h w)) = F w ζ := by
    change (g w ζ / (C * A w ζ)) / _ = g w ζ / (∏ h ∈ S, D h w ζ)
    rw [div_div, ← Finset.prod_sdiff (f := fun h => D h w ζ) hPS, hprod P hPS]
    change g w ζ / (C * A w ζ * _) = g w ζ / (A w ζ * (C * _))
    rw [mul_left_comm (A w ζ), mul_assoc]
  have hG : ∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      DifferentiableOn ℂ (G w) (Icc b a ×ℂ Icc (-H w) (H w)) := by
    filter_upwards [hg] with w hw
    have hA : DifferentiableOn ℂ (A w) (Icc b a ×ℂ Icc (-H w) (H w)) := by
      apply DifferentiableOn.fun_finsetProd
      intro h hh
      have hD : D h w = fun ζ => (c : ℂ) * (ζ - q h w) :=
        funext fun ζ => hfactor w ζ h (Finset.mem_sdiff.mp hh).1
      rw [hD]
      exact (differentiableOn_id.sub (differentiableOn_const (q h w))).const_mul (c : ℂ)
    refine hw.div (hA.const_mul C) fun ζ hζ => mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => hc'
    · refine Finset.prod_ne_zero_iff.mpr fun h hh => ?_
      obtain ⟨hhS, hhP⟩ := Finset.mem_sdiff.mp hh
      rw [hfactor w ζ h hhS]
      refine mul_ne_zero hc' (sub_ne_zero.mpr fun heq => hhP ?_)
      have hreal : ζ.re ∈ Icc b a := (mem_reProdIm.mp hζ).1
      rw [heq, hre] at hreal
      have hwall := hwalls h hhS
      exact Finset.mem_filter.mpr ⟨hhS,
        lt_of_le_of_ne hreal.1 hwall.1.symm, lt_of_le_of_ne hreal.2 hwall.2⟩
  have hq : ∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      Set.InjOn (fun h => q h w) P :=
    Eventually.of_forall fun w =>
      (singletonLinePole_injOn_of_close hm x t hc.ne' S hsep hclose w).mono hPS
  have hP : ∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      ∀ h ∈ P, b < (q h w).re ∧ (q h w).re < a :=
    Eventually.of_forall fun w h hh => by
      rw [hre]
      exact (Finset.mem_filter.mp hh).2
  let ℓ (h : Fin k) : (ℝ ∙ u)ᗮ →L[ℝ] ℝ :=
    (-c⁻¹) • (intervalCentreDifference hm t h).comp ((ℝ ∙ u)ᗮ).subtypeL
  have him (h : Fin k) (w : (ℝ ∙ u)ᗮ) : (q h w).im = ℓ h w := by
    simp [q, ℓ, singletonLinePole_im, div_eq_mul_inv, mul_comm]
  have hPim : ∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)), ∀ h ∈ P,
      (q h w).im ≠ -H w ∧ (q h w).im ≠ H w := by
    simpa only [him, H] using
      @ae_linearHeights_ne_ballEndpoints (↥((ℝ ∙ u)ᗮ))
        (Submodule.normedAddCommGroup _) (Submodule.normedSpace _)
        inferInstance inferInstance inferInstance (volume (α := (ℝ ∙ u)ᗮ)) inferInstance _ P ℓ R hR
  have hcoeff (w : (ℝ ∙ u)ᗮ) (h : Fin k) (hh : h ∈ P) :
      indexedPoleCoefficient (G w) P (fun j => q j w) h =
        g w (q h w) / ((c : ℂ) * ∏ j ∈ S.erase h, D j w (q h w)) := by
    let ζ := q h w
    have hsub : P.erase h ⊆ S.erase h := Finset.erase_subset_erase h hPS
    have hdiff : S.erase h \ P.erase h = S \ P := by
      ext j
      by_cases hj : j = h
      · simp [hj, hh]
      · simp [Finset.mem_erase, hj]
    have hC : (c : ℂ) * (∏ _j ∈ P.erase h, (c : ℂ)) = C :=
      Finset.mul_prod_erase P (fun _ => (c : ℂ)) hh
    change g w ζ / (C * A w ζ) / (∏ j ∈ P.erase h, (ζ - q j w)) =
      g w ζ / ((c : ℂ) * ∏ j ∈ S.erase h, D j w ζ)
    rw [div_div, ← Finset.prod_sdiff (f := fun j => D j w ζ) hsub, hdiff,
      hprod (P.erase h) ((Finset.erase_subset h P).trans hPS)]
    change g w ζ / (C * A w ζ * _) =
      g w ζ / ((c : ℂ) * (A w ζ * ((∏ _j ∈ P.erase h, (c : ℂ)) * _)))
    rw [← mul_assoc (A w ζ), mul_comm (A w ζ), ← mul_assoc, ← mul_assoc, hC]
  have hsum (w : (ℝ ∙ u)ᗮ) :
      (∑ h ∈ P with -H w < (q h w).im ∧ (q h w).im < H w,
          indexedPoleCoefficient (G w) P (fun j => q j w) h) =
        ∑ h ∈ P with -H w < (q h w).im ∧ (q h w).im < H w,
          g w (q h w) / ((c : ℂ) * ∏ j ∈ S.erase h, D j w (q h w)) :=
    Finset.sum_congr rfl fun h hh => hcoeff w h (Finset.mem_filter.mp hh).1
  have hshift := setIntegral_closedBall_sub_eq_indexedResidues hu P q G hR.le hba hq hP hPim hG
    (by simpa only [hF] using ha) (by simpa only [hF] using hb)
    (by simpa only [hF] using htop) (by simpa only [hF] using hbot)
  simp only [hF] at hshift
  change _ = (2 * Real.pi : ℂ) * I * (∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R,
    ∑ h ∈ P with -H w < (q h w).im ∧ (q h w).im < H w,
      indexedPoleCoefficient (G w) P (fun j => q j w) h) + _ at hshift
  simpa only [hsum] using hshift

end Langlands.Global.GeneralLinearResidual
