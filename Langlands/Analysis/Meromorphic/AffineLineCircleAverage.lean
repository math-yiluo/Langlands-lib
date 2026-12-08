import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Cauchy averages along affine complex lines

A Banach-valued lift of a scalar-evaluated family can be recovered continuously
from its values on nearby affine circles. Scalar bounds on the circles also
bound the values at their centres.
-/

open Filter MeasureTheory Metric Real Set
open scoped Topology

noncomputable section

namespace Langlands.Analysis.Meromorphic

variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The average of `F` on the circle `z + ζ • v` for `‖ζ‖ = |R|`. -/
def affineLineCircleAverage (F : Z → X) (v : Z) (R : ℝ) (z : Z) : X :=
  circleAverage (fun ζ => F (z + ζ • v)) 0 R

/-- Averaging a continuous function on the translated circles is continuous in the centre. -/
theorem continuousOn_affineLineCircleAverage [LocallyCompactSpace Z]
    {F : Z → X} {v : Z} {R : ℝ} {U W : Set Z} (hU : IsOpen U) (hF : ContinuousOn F W)
    (hW : ∀ z ∈ U, MapsTo (fun ζ : ℂ => z + ζ • v) (sphere 0 |R|) W) :
    ContinuousOn (affineLineCircleAverage F v R) U := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let ψ : U × ℝ → Z := fun x => x.1.val + circleMap 0 R x.2 • v
  have hψ : Continuous ψ := by
    dsimp [ψ]
    fun_prop
  have hψW (x : U × ℝ) : ψ x ∈ W :=
    hW x.1 x.1.property (circleMap_mem_sphere' 0 R x.2)
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun z : U => fun θ : ℝ => F (ψ (z, θ)))
    (hF.comp_continuous hψ hψW) (isCompact_Icc (α := ℝ) (a := 0) (b := 2 * π))
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : U => (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, F (ψ (z, θ)))
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact h.const_smul ((2 * π)⁻¹ : ℝ)

/-- If separating continuous evaluations of `q` satisfy the scalar Cauchy formula
and are represented on the circles by `F`, their vector value is the average of `F`. -/
theorem eq_affineLineCircleAverage_of_evaluations [CompleteSpace X]
    {ι : Type*} (L : ι → X →L[ℂ] ℂ)
    (hsep : ∀ a b, (∀ i, L i a = L i b) → a = b)
    {q F : Z → X} {v z : Z} {R : ℝ}
    (hF : ContinuousOn (fun ζ : ℂ => F (z + ζ • v)) (sphere 0 |R|))
    (hhol : ∀ i, DiffContOnCl ℂ (fun ζ : ℂ => L i (q (z + ζ • v))) (ball 0 |R|))
    (heq : ∀ ζ ∈ sphere (0 : ℂ) |R|, ∀ i, L i (q (z + ζ • v)) = L i (F (z + ζ • v))) :
    q z = affineLineCircleAverage F v R z := by
  apply hsep
  intro i
  calc
    L i (q z) = circleAverage (fun ζ : ℂ => L i (q (z + ζ • v))) 0 R := by
      simpa only [zero_smul, add_zero] using (hhol i).circleAverage.symm
    _ = circleAverage (fun ζ : ℂ => L i (F (z + ζ • v))) 0 R :=
      circleAverage_congr_sphere fun ζ hζ => heq ζ hζ i
    _ = L i (affineLineCircleAverage F v R z) :=
      ((L i).restrictScalars ℝ).circleAverage_comp_comm hF.circleIntegrable'

/-- A Banach-valued family is continuous when separating scalar evaluations are
holomorphic on the discs and agree with a continuous family on the circles. -/
theorem continuousOn_of_affineLineCircle_evaluations [CompleteSpace X] [LocallyCompactSpace Z]
    {ι : Type*} (L : ι → X →L[ℂ] ℂ)
    (hsep : ∀ a b, (∀ i, L i a = L i b) → a = b)
    {q F : Z → X} {v : Z} {R : ℝ} {U W : Set Z} (hU : IsOpen U) (hF : ContinuousOn F W)
    (hW : ∀ z ∈ U, MapsTo (fun ζ : ℂ => z + ζ • v) (sphere 0 |R|) W)
    (hhol : ∀ z ∈ U, ∀ i,
      DiffContOnCl ℂ (fun ζ : ℂ => L i (q (z + ζ • v))) (ball 0 |R|))
    (heq : ∀ z ∈ U, ∀ ζ ∈ sphere (0 : ℂ) |R|, ∀ i,
      L i (q (z + ζ • v)) = L i (F (z + ζ • v))) : ContinuousOn q U := by
  refine (continuousOn_affineLineCircleAverage hU hF hW).congr fun z hz => ?_
  exact eq_affineLineCircleAverage_of_evaluations L hsep
    (hF.comp (by fun_prop) (hW z hz)) (hhol z hz) (heq z hz)

/-- A norm bound on an affine circle bounds the value at its centre when the
restriction to the disc is holomorphic. -/
theorem norm_le_of_affineLineCircle_bound {f : Z → X} {v z : Z} {R C : ℝ} [CompleteSpace X]
    (hhol : DiffContOnCl ℂ (fun ζ : ℂ => f (z + ζ • v)) (ball 0 |R|))
    (hbound : ∀ ζ ∈ sphere (0 : ℂ) |R|, ‖f (z + ζ • v)‖ ≤ C) : ‖f z‖ ≤ C := by
  calc
    ‖f z‖ = ‖affineLineCircleAverage f v R z‖ := by
      rw [affineLineCircleAverage, hhol.circleAverage, zero_smul, add_zero]
    _ ≤ circleAverage (fun ζ : ℂ => ‖f (z + ζ • v)‖) 0 R :=
      norm_circleAverage_le_circleAverage_norm
    _ ≤ C := circleAverage_mono_on_of_le_circle
      ((hhol.continuousOn_ball.mono sphere_subset_closedBall).norm.circleIntegrable') hbound

/-- Scalar holomorphy on affine discs and a common bound on their circles give
continuity of the composite with a continuous curve of vectors. -/
theorem continuousAt_composition_of_affineLineCircle_bound
    {P Y : Type*} [TopologicalSpace P] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A : Y → X →ₗ[ℂ] ℂ} {q : P → X} {ψ : P → Y} {z₀ : P}
    (hq : ContinuousAt q z₀) (hψ : ContinuousAt ψ z₀)
    (hA : ContinuousAt (fun y => A y (q z₀)) (ψ z₀))
    {v : Y} {R C : ℝ}
    (hdisc : ∀ᶠ y in 𝓝 (ψ z₀), ∀ x,
      DiffContOnCl ℂ (fun ζ : ℂ => A (y + ζ • v) x) (ball 0 |R|))
    (hbound : ∀ᶠ y in 𝓝 (ψ z₀), ∀ ζ ∈ sphere (0 : ℂ) |R|, ∀ x,
      ‖A (y + ζ • v) x‖ ≤ C * ‖x‖) :
    ContinuousAt (fun z => A (ψ z) (q z)) z₀ := by
  have hcentre : ∀ᶠ y in 𝓝 (ψ z₀), ∀ x, ‖A y x‖ ≤ C * ‖x‖ := by
    filter_upwards [hdisc, hbound] with y hy hby x
    exact norm_le_of_affineLineCircle_bound (f := fun u => A u x) (v := v) (z := y)
      (hy x) (fun ζ hζ => hby ζ hζ x)
  have hsmall : Tendsto (fun z => A (ψ z) (q z - q z₀)) (𝓝 z₀) (𝓝 0) := by
    refine squeeze_zero_norm' ((hψ.eventually hcentre).mono fun z hz => hz (q z - q z₀)) ?_
    have hdiff : ContinuousAt (fun z => q z - q z₀) z₀ := hq.sub continuousAt_const
    simpa only [sub_self, norm_zero, mul_zero] using (hdiff.norm.const_mul C).tendsto
  have hsum := hsmall.add (hA.comp hψ).tendsto
  simpa only [ContinuousAt, Function.comp_apply, map_sub, sub_add_cancel, zero_add] using hsum

end Langlands.Analysis.Meromorphic
