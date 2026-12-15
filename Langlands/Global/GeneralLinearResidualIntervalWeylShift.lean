import Langlands.Global.GeneralLinearResidualIntervalGramSpan
import Langlands.Global.GeneralLinearResidualSingletonStripDecay
import Langlands.Global.GeneralLinearResidualSingletonAffineJoin

/-! # Singleton contour shifts with Weyl translation factors -/
noncomputable section
open Complex Filter Langlands.Analysis MeasureTheory Set Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart

variable {r : ℕ} (C : HeightIntervalChart r)
local notation "Y" => (Fin r → ℝ)
local notation "W" => Equiv.Perm (Fin r)
local notation "E" => IntervalCentreEuclideanSpace C.m C.d

/-- Block parameters along a complex line with fixed transverse imaginary part. -/
def lineParameter (x : C.Centre) (u w : E) (ζ : ℂ) (j : Fin r) : ℂ :=
  intervalArray (C.m (C.slots j).1) (intervalCentreLine C.hm x u w ζ (C.slots j).1) (C.slots j).2

theorem differentiable_lineParameter (x : C.Centre) (u w : E) :
    Differentiable ℂ (C.lineParameter x u w) := by
  apply differentiable_pi.mpr
  intro j
  unfold lineParameter intervalArray intervalCentreLine
  fun_prop

theorem continuous_lineParameter (x : C.Centre) (u : E) :
    Continuous (fun p : (ℝ ∙ u)ᗮ × ℂ => C.lineParameter x u p.1 p.2) := by
  apply continuous_pi
  intro j
  unfold lineParameter intervalArray intervalCentreLine
  have he := (intervalCentreEuclideanEquiv C.m C.d C.hm).symm.toContinuousLinearEquiv.continuous
  exact continuous_const.add ((continuous_const.add ((Complex.continuous_ofReal.comp
    ((continuous_apply _).comp (continuous_subtype_val.comp
      (he.comp (continuous_subtype_val.comp continuous_fst))))).mul continuous_const)).add
        (continuous_snd.mul continuous_const))

theorem weylHeightTest_strip_bound (x : C.Centre) (u : E) (τ : W) (y z : Y) (b a : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : E) (ζ : ℂ), ζ.re ∈ Icc b a →
      ‖weylHeightTest τ y z (C.lineParameter x u w ζ)‖ ≤ B := by
  have hc : Continuous (fun v : ℝ => weylHeightTest τ y z (C.lineParameter x u 0 v)) :=
    (weylHeightTest_differentiable τ y z).continuous.comp
      ((C.differentiable_lineParameter x u 0).continuous.comp Complex.continuous_ofReal)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hc.norm).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun w ζ hζ => ?_⟩
  apply le_trans _ (le_max_left B 0)
  refine le_trans (le_of_eq (norm_weylHeightTest_eq τ y z ?_)) (hB ⟨ζ.re, hζ, rfl⟩)
  intro j
  simp [lineParameter, intervalArray, intervalCentreLine]

theorem stripDecay_mul_weylHeightTest (x : C.Centre) {u : E} (hu : ‖u‖ = 1)
    (τ : W) (y z : Y) {a b : ℝ} {g : (ℝ ∙ u)ᗮ → ℂ → ℂ}
    (h : HasIntervalCentreStripDecay hu b a g) :
    HasIntervalCentreStripDecay hu b a (fun w ζ =>
      g w ζ * weylHeightTest τ y z (C.lineParameter x u w ζ)) := by
  obtain ⟨M, p, hM, hp, hg⟩ := h
  obtain ⟨B, hB, htest⟩ := C.weylHeightTest_strip_bound x u τ y z b a
  refine ⟨M * B, p, mul_nonneg hM hB, hp, fun w ζ hζ => ?_⟩
  rw [norm_mul, mul_right_comm M B]
  exact mul_le_mul (hg w ζ hζ) (htest w ζ hζ) (norm_nonneg _) (by positivity)

/-- A wall integral with the two translation characters in the original block order. -/
def wallEntry (x : C.Centre) {u : E} (hu : ‖u‖ = 1) (τ : W) (F : (ℝ ∙ u)ᗮ → ℂ → ℂ)
    (a : ℝ) (y z : Y) : ℂ :=
  conj (∫ v : E, intervalCentreWallIntegrand hu F a v *
    weylHeightTest τ y z (C.lineParameter x u ((unitLineCoordinates u hu).symm v).1
      (a + ((unitLineCoordinates u hu).symm v).2 * I)))

/-- The residue integral on the crossing plane, with the test evaluated at the pole. -/
def poleEntry (x : C.Centre) {t h : Fin C.k} (hrank : C.d t = C.d h)
    {u : E} (hu : ‖u‖ = 1) (c : ℝ) (τ : W) (K : E → ℂ) (y z : Y) : ℂ :=
  conj (∫ v : (ℝ ∙ intervalCentreDifferenceUnitNormal C.hm hrank)ᗮ,
    let w := ((unitLineCoordinates u hu).symm v.val).1
    K v * weylHeightTest τ y z (C.lineParameter x u w (singletonLinePole C.hm x t c h w)))

/-- Shift the wall and retain each pair of translation characters in the residue integrals. -/
theorem wallEntry_shift (x : C.Centre) {t : Fin C.k} (ht : C.m t = 1)
    {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hdir : ∀ h ≠ t, intervalCentreDifference C.hm t h u = c)
    (S : Finset (Fin C.k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {b a : ℝ} (hba : b ≤ a) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) (τ : W)
    (hrank : ∀ h : S, C.d t = C.d h)
    (hcross : ∀ h ∈ S, b < (singletonLinePole C.hm x t c h 0).re ∧
      (singletonLinePole C.hm x t c h 0).re < a)
    (hg : ∀ᵐ w : (ℝ ∙ u)ᗮ, DifferentiableOn ℂ (g w) (Icc b a ×ℂ univ))
    (hgm : Measurable (Function.uncurry g)) (hdecay : HasIntervalCentreStripDecay hu b a g) :
    let F := fun (w : (ℝ ∙ u)ᗮ) ζ => g w ζ / ∏ h ∈ S, singletonLineFactor C.hm x u t h w ζ
    let K := singletonPlaneResidueCoefficient C.hm x t hu c S g
    C.wallEntry x hu τ F a = C.wallEntry x hu τ F b + (2 * Real.pi : ℂ) •
      ∑ h ∈ S.attach, (√((C.m t : ℝ) * (C.m h : ℝ) / ((C.m t : ℝ) + (C.m h : ℝ))) : ℂ) •
        C.poleEntry x (hrank h) hu c τ (K h) := by
  intro F K
  funext y z
  let G (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) := g w ζ * weylHeightTest τ y z (C.lineParameter x u w ζ)
  have hG : ∀ᵐ w, DifferentiableOn ℂ (G w) (Icc b a ×ℂ univ) := by
    filter_upwards [hg] with w hw
    exact hw.mul ((weylHeightTest_differentiable τ y z).comp
      (C.differentiable_lineParameter x u w)).differentiableOn
  have hGm : Measurable (Function.uncurry G) :=
    hgm.mul ((weylHeightTest_differentiable τ y z).continuous.comp
      (C.continuous_lineParameter x u)).measurable
  have hs := integral_singletonPlaneShift_of_decay C.hm x ht hu hc hdir S htS hsep hclose
    hba G hrank hcross hG hGm (C.stripDecay_mul_weylHeightTest x hu τ y z hdecay)
  have he : ∀ A B D : ℂ, I * A - I * B = (2 * Real.pi : ℂ) * I * D →
      conj A = conj B + (2 * Real.pi : ℂ) * conj D := by
    intro A B D h
    have eq : A = B + (2 * Real.pi : ℂ) * D := by
      apply mul_left_cancel₀ I_ne_zero
      linear_combination h
    rw [eq, map_add, map_mul, map_mul, map_ofNat, Complex.conj_ofReal]
  have e := he _ _ _ hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, wallEntry, poleEntry,
    F, K, G, intervalCentreWallIntegrand, singletonPlaneResidueCoefficient, mul_div_right_comm,
    Complex.real_smul, map_sum, map_mul, Complex.conj_ofReal] at e ⊢
  exact e

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
