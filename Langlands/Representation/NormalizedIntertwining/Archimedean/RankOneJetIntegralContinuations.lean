import Langlands.Analysis.Meromorphic.CompactJetIntegralComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactTestJetMellinOperators
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Weighted root integrals on compact test jets -/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff
open Langlands.Analysis Langlands.TruncatedMellin

namespace Langlands.NormalizedIntertwining.Archimedean

universe v

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

namespace RealRankOneFourier

open Langlands.Archimedean.RealSwapLandingRankOne (cotan cotan_injOn)

/-- The inverse cotangent coordinate with values in `(0, π)`. -/
def cotangentAngle (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x

theorem continuous_cotangentAngle : Continuous cotangentAngle :=
  continuous_const.sub Real.continuous_arctan

theorem cotangentAngle_mem_Ioo (x : ℝ) : cotangentAngle x ∈ Ioo 0 Real.pi := by
  unfold cotangentAngle
  exact ⟨by linarith [Real.arctan_lt_pi_div_two x],
    by linarith [Real.neg_pi_div_two_lt_arctan x]⟩

theorem cotan_cotangentAngle (x : ℝ) : cotan (cotangentAngle x) = x := by
  rw [cotangentAngle, cotan, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

theorem cotangentAngle_cotan {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    cotangentAngle (cotan θ) = θ :=
  cotan_injOn (cotangentAngle_mem_Ioo _) hθ (cotan_cotangentAngle _)

/-- The scalar kernel in the real root coordinate associated with the cotangent chart. -/
def cotangentMellinWeight (u : ℂ) (x : ℝ) : ℂ :=
  (Real.sin (cotangentAngle x) : ℂ) ^ (u + 1)

theorem integrable_cotangentMellinWeight {u : ℂ} (hu : 0 < u.re) :
    Integrable (cotangentMellinWeight u) := by
  have h : HasCotangentAmplitude (cotangentMellinWeight u) (fun _ => (1 : ℂ)) u := by
    intro θ hθ
    simp [cotangentMellinWeight, cotangentAngle_cotan hθ]
  exact h.integrable continuous_const hu

/-- Weighted real root integrals of finite jet evaluations admit a continuation
after clearing the cotangent Mellin denominator. -/
theorem hasCompactJetIntegralContinuation_cotangent (K : Compacts W) (q N : ℕ)
    (hq : N + 1 < q) {B : ℝ → W} (hB : ContDiff ℝ (N + 1) B) :
    HasCompactJetIntegralContinuation F K q volume (B ∘ cotangentAngle) cotangentMellinWeight
      (denominator (N + 1)) {u | -((N + 1 : ℕ) : ℝ) < u.re} {u | 0 < u.re} := by
  obtain ⟨hD, hI⟩ := compactTestJetCotangentOperator_spec (F := F) K q N hq hB
  refine ⟨compactTestJetCotangentOperator K q N B, hD, ?_⟩
  intro u hu j
  apply hI hu j
  intro θ hθ
  simp [cotangentMellinWeight, Function.comp_apply, cotangentAngle_cotan hθ]

end RealRankOneFourier

namespace ComplexRankOne

/-- The radial reciprocal and the principal argument in the complex root coordinate. -/
def polarMellinCoordinates (z : ℂ) : ℝ × ℝ :=
  (radialParameter ‖z‖, Complex.arg z)

theorem measurable_polarMellinCoordinates : Measurable polarMellinCoordinates := by
  have hr : Continuous (fun z : ℂ => radialParameter ‖z‖) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
      (fun z => (Real.sqrt_pos.2 (by positivity : 0 < 1 + ‖z‖ ^ 2)).ne')
  exact hr.measurable.prodMk Complex.measurable_arg

/-- The scalar kernel in the complex root coordinate associated with the polar chart. -/
def polarMellinWeight (u : ℂ) (z : ℂ) : ℂ :=
  ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-u - 1)

theorem integrable_polarMellinWeight {u : ℂ} (hu : 0 < u.re) :
    Integrable (polarMellinWeight u) := by
  have hi := ComplexRankOneMoments.integrable_monomial 0 0 (d := -u - 1) (by
    simp
    linarith)
  have he : ComplexRankOneMoments.monomial 0 0 (-u - 1) = polarMellinWeight u := by
    funext z
    simp [ComplexRankOneMoments.monomial, polarMellinWeight]
  exact he ▸ hi

/-- Weighted complex root integrals of finite jet evaluations admit a continuation
after clearing the polar Mellin denominator. -/
theorem hasCompactJetIntegralContinuation_polar (K : Compacts W) (q N : ℕ)
    (hq : N + 1 < q) {B : ℝ × ℝ → W} (hB : Continuous B)
    (hBS : ContDiffOn ℝ (N + 1) B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    HasCompactJetIntegralContinuation F K q volume (B ∘ polarMellinCoordinates) polarMellinWeight
      (fun u => denominator (N + 1) (2 * u))
      {u | -((N + 1 : ℕ) : ℝ) < (2 * u).re} {u | 0 < u.re} := by
  obtain ⟨hD, hI⟩ := compactTestJetPolarOperator_spec_of_aestronglyMeasurable
    (F := F) K q N hq hB hBS
  refine ⟨compactTestJetPolarOperator K q N B, hD, ?_⟩
  intro u hu j
  have hweight : Continuous (polarMellinWeight u) :=
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2))).cpow
      continuous_const (fun z =>
        Complex.ofReal_mem_slitPlane.mpr (by positivity : 0 < 1 + ‖z‖ ^ 2))
  have hEval : Continuous (fun p => compactTestJetEval K q (B p) j) :=
    ((contDiff_compactTestJetEval (F := F) K q (N + 1) hq).continuous.comp hB).clm_apply
      continuous_const
  apply hI hu j
  · have hm := hEval.comp_stronglyMeasurable measurable_polarMellinCoordinates.stronglyMeasurable
    exact hweight.aestronglyMeasurable.smul hm.aestronglyMeasurable
  · intro r hr θ hθ
    have hp : Complex.polarCoord (Complex.polarCoord.symm (r, θ)) = (r, θ) :=
      Complex.polarCoord.right_inv ⟨hr, hθ⟩
    rw [Complex.polarCoord_apply] at hp
    have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := congrArg Prod.fst hp
    have ha : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := congrArg Prod.snd hp
    simp only [polarMellinWeight, Function.comp_apply, polarMellinCoordinates]
    rw [hn, ha]

end ComplexRankOne

end Langlands.NormalizedIntertwining.Archimedean
