import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Scalar profiles of positive-orthant integrals

Integration of a function of the coordinate sum over a positive orthant is
iterated upper integration of the function of one real variable.
-/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

namespace Langlands.RealReductive

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrate a test of the sum of the positive coordinates and a real translation. -/
def unitaryOrthantProfile (ι : Type*) [Fintype ι] (f : ℝ → E) (t : ℝ) : E :=
  ∫ u in (univ.pi fun _ : ι => Ioi (0 : ℝ)), f (t + ∑ i, u i)

private abbrev halfLineMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem orthantMeasure_eq_pi (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (univ.pi fun _ => Ioi 0) =
      Measure.pi (fun _ : ι => halfLineMeasure) :=
  Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ)) (fun _ => Ioi 0)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrable_orthantProfile (ι : Type*) [Fintype ι]
    {f : ℝ → E} {R : ℝ} (hf : Continuous f) (hR : ∀ t ≥ R, f t = 0) (t : ℝ) :
    Integrable (fun u : ι → ℝ => f (t + ∑ i, u i))
      (Measure.pi (fun _ : ι => halfLineMeasure)) := by
  let box : Set (ι → ℝ) := Icc (fun _ => 0) (fun _ => max (R - t) 0)
  let s : Set (ι → ℝ) := univ.pi fun _ => Ioi 0
  have hbox : IsCompact box := isCompact_Icc
  have hs : MeasurableSet s := MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  have hc : Continuous (fun u : ι → ℝ => f (t + ∑ i, u i)) := by fun_prop
  rw [← orthantMeasure_eq_pi]
  refine (hc.continuousOn.integrableOn_compact hbox).integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_restrict_mem (μ := volume) hs] with u hu hub
  have hpos (i : ι) : 0 < u i := hu i (mem_univ i)
  apply hR
  by_contra! h
  apply hub
  refine ⟨fun i => (hpos i).le, fun i => ?_⟩
  have hi : u i ≤ ∑ j, u j :=
    Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)
  exact (hi.trans (by linarith)).trans (le_max_left _ _)

omit [CompleteSpace E] in
private theorem orthantProfile_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : ℝ → E) :
    unitaryOrthantProfile ι f = unitaryOrthantProfile κ f := by
  funext t
  unfold unitaryOrthantProfile
  rw [orthantMeasure_eq_pi, orthantMeasure_eq_pi]
  let T := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e
  have hT : MeasurePreserving T (Measure.pi (fun _ : ι => halfLineMeasure))
      (Measure.pi (fun _ : κ => halfLineMeasure)) :=
    measurePreserving_piCongrLeft (fun _ : κ => halfLineMeasure) e
  rw [← hT.integral_comp' (fun u : κ → ℝ => f (t + ∑ i, u i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hsum : ∑ i, u i = ∑ i, T u i := by
    simpa only [T, MeasurableEquiv.piCongrLeft_apply_apply] using e.sum_comp (T u)
  change f (t + ∑ i, u i) = f (t + ∑ i, T u i)
  rw [hsum]

private theorem orthantProfile_zero (f : ℝ → E) : unitaryOrthantProfile (Fin 0) f = f := by
  funext t
  unfold unitaryOrthantProfile
  rw [orthantMeasure_eq_pi, Measure.pi_of_empty, integral_dirac]
  simp

omit [CompleteSpace E] in
private theorem orthantProfile_succ (d : ℕ) {f : ℝ → E} {R : ℝ}
    (hf : Continuous f) (hR : ∀ t ≥ R, f t = 0) (t : ℝ) :
    unitaryOrthantProfile (Fin (d + 1)) f t =
      ∫ u in Ioi (0 : ℝ), unitaryOrthantProfile (Fin d) f (t + u) := by
  let T := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  let ν := Measure.pi (fun _ : Fin d => halfLineMeasure)
  let g (x : ℝ × (Fin d → ℝ)) := f (t + x.1 + ∑ i, x.2 i)
  have hT : MeasurePreserving T (Measure.pi (fun _ : Fin (d + 1) => halfLineMeasure))
      (halfLineMeasure.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => halfLineMeasure) 0
  have hg (x : Fin (d + 1) → ℝ) : g (T x) = f (t + ∑ i, x i) := by
    change f (t + x 0 + ∑ i : Fin d, x i.succ) = _
    rw [Fin.sum_univ_succ, add_assoc]
  have hgi : Integrable g (halfLineMeasure.prod ν) :=
    (hT.integrable_comp_emb T.measurableEmbedding).1 (by
      rw [show g ∘ T = _ from funext hg]
      exact integrable_orthantProfile (Fin (d + 1)) hf hR t)
  simp only [unitaryOrthantProfile, orthantMeasure_eq_pi]
  calc
    _ = ∫ x, g (T x) ∂Measure.pi (fun _ : Fin (d + 1) => halfLineMeasure) := by
      simp only [hg]
    _ = ∫ x, g x ∂(halfLineMeasure.prod ν) := hT.integral_comp' g
    _ = _ := integral_prod g hgi

/-- The upper primitive with upper endpoint `R`. -/
def unitaryUpperPrimitive (R : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ u in t..R, f u

private theorem upperPrimitive_hasDerivAt {R t : ℝ} {f : ℝ → E} (hf : Continuous f) :
    HasDerivAt (unitaryUpperPrimitive R f) (-f t) t :=
  intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t R)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt

private theorem upperPrimitive_smooth {R : ℝ} {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (unitaryUpperPrimitive R f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (upperPrimitive_hasDerivAt hf.continuous).differentiableAt, ?_⟩
  have hd : deriv (unitaryUpperPrimitive R f) = fun t => -f t :=
    funext fun _ => (upperPrimitive_hasDerivAt hf.continuous).deriv
  rw [hd]
  exact hf.neg

omit [CompleteSpace E] in
private theorem upperPrimitive_eq_zero {R : ℝ} {f : ℝ → E} (hR : ∀ t ≥ R, f t = 0)
    {t : ℝ} (ht : R ≤ t) : unitaryUpperPrimitive R f t = 0 := by
  unfold unitaryUpperPrimitive
  rw [intervalIntegral.integral_symm R t, neg_eq_zero]
  calc
    (∫ u in R..t, f u) = ∫ u in R..t, (0 : E) := by
      refine intervalIntegral.integral_congr (fun u hu => hR u ?_)
      rw [uIcc_of_le ht] at hu
      exact hu.1
    _ = 0 := by simp

omit [CompleteSpace E] in
private theorem integral_Ioi_translate_eq_upperPrimitive {f : ℝ → E} {R : ℝ}
    (hR : ∀ t ≥ R, f t = 0) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), f (t + u)) = unitaryUpperPrimitive R f t := by
  by_cases ht : R ≤ t
  · rw [upperPrimitive_eq_zero hR ht]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun u hu => hR _ ?_)
    exact ht.trans (le_add_of_nonneg_right hu.le)
  · have hb : 0 ≤ R - t := by linarith
    calc
      (∫ u in Ioi (0 : ℝ), f (t + u)) = ∫ u in Ioc 0 (R - t), f (t + u) := by
        have h := setIntegral_eq_integral_of_ae_compl_eq_zero (μ := halfLineMeasure)
          (s := Ioc 0 (R - t)) (f := fun u => f (t + u)) (by
            filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu hus
            apply hR
            by_contra! hlt
            exact hus ⟨hu, by linarith⟩)
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr Ioc_subset_Ioi_self] at h
        exact h.symm
      _ = ∫ u in 0..(R - t), f (t + u) := (intervalIntegral.integral_of_le hb).symm
      _ = unitaryUpperPrimitive R f t := by
        rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]
        rfl

private theorem upperPrimitive_iterate_smooth (d : ℕ) {R : ℝ} {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ ((unitaryUpperPrimitive R)^[d] f) := by
  induction d with
  | zero => exact hf
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact upperPrimitive_smooth ih

omit [CompleteSpace E] in
private theorem upperPrimitive_iterate_eq_zero (d : ℕ) {R : ℝ} {f : ℝ → E}
    (hR : ∀ t ≥ R, f t = 0) : ∀ t ≥ R, (unitaryUpperPrimitive R)^[d] f t = 0 := by
  induction d with
  | zero => exact hR
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ ht => upperPrimitive_eq_zero ih ht

/-- The profile is the upper primitive iterated once for each coordinate. -/
theorem unitaryOrthantProfile_eq_iterate (ι : Type*) [Fintype ι] {R : ℝ} {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hR : ∀ t ≥ R, f t = 0) :
    unitaryOrthantProfile ι f = (unitaryUpperPrimitive R)^[Fintype.card ι] f := by
  rw [orthantProfile_reindex (Fintype.equivFin ι) f]
  generalize Fintype.card ι = d
  induction d with
  | zero => exact orthantProfile_zero f
  | succ d ih =>
    funext t
    rw [orthantProfile_succ d hf.continuous hR, ih, Function.iterate_succ_apply']
    exact integral_Ioi_translate_eq_upperPrimitive (upperPrimitive_iterate_eq_zero d hR) t

theorem contDiff_unitaryOrthantProfile (ι : Type*) [Fintype ι] {R : ℝ} {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hR : ∀ t ≥ R, f t = 0) :
    ContDiff ℝ ∞ (unitaryOrthantProfile ι f) := by
  rw [unitaryOrthantProfile_eq_iterate ι hf hR]
  exact upperPrimitive_iterate_smooth _ hf

/-- Recover the test, with one minus sign for each coordinate. -/
theorem iteratedDeriv_unitaryOrthantProfile (ι : Type*) [Fintype ι] {R : ℝ} {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hR : ∀ t ≥ R, f t = 0) (t : ℝ) :
    iteratedDeriv (Fintype.card ι) (unitaryOrthantProfile ι f) t =
      (-1 : ℝ) ^ Fintype.card ι • f t := by
  rw [unitaryOrthantProfile_eq_iterate ι hf hR]
  generalize Fintype.card ι = d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ']
    have hd : deriv (unitaryUpperPrimitive R ((unitaryUpperPrimitive R)^[d] f)) =
        (-1 : ℝ) • (unitaryUpperPrimitive R)^[d] f :=
      funext fun u => by
        simpa using
          (upperPrimitive_hasDerivAt (upperPrimitive_iterate_smooth d hf).continuous
            (R := R) (t := u)).deriv
    rw [hd, iteratedDeriv_const_smul_field, ih, smul_smul, pow_succ']

end

end Langlands.RealReductive
