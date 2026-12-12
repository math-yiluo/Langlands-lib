import Langlands.Analysis.Meromorphic.GammaRegularizedMellin
import Langlands.LocalFactor.Archimedean.Definitions
import Langlands.Representation.NormalizedIntertwining.Archimedean.RankOneJetIntegralContinuations
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCotangentMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity

/-! # Exact entire real cotangent integrals -/

noncomputable section

open MeasureTheory Set
open Langlands.Archimedean.RealBlockFourierFinite
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneMoments
open Langlands.TruncatedMellin (gammaRegularizedMellin)
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

private theorem hasCotangentAmplitude_weight (F : ℝ → ℂ) (u : ℂ) :
    HasCotangentAmplitude (fun t => cotangentMellinWeight u t * F (cotangentAngle t)) F u := by
  intro θ hθ
  simp [cotangentMellinWeight, cotangentAngle_cotan hθ, smul_eq_mul]

private theorem differentiable_pi_cpow : Differentiable ℂ (fun u : ℂ => (Real.pi : ℂ) ^ u) :=
  fun u => ((hasDerivAt_id u).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt

private theorem gammaReal_denominator_eq (u : ℂ) :
    gammaReal.denominator u = (Real.pi : ℂ) ^ (u / 2) * (Complex.Gamma (u / 2))⁻¹ := by
  change (Complex.Gammaℝ u)⁻¹ = _
  rw [Complex.Gammaℝ_def, mul_inv, ← Complex.cpow_neg, neg_div, neg_neg]

/-- In degree two the real Tate denominator regularizes the cotangent integral
with any smooth angular amplitude. -/
theorem exists_kpQuadraticCotangentEntire {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ u, 0 < u.re →
      let J := fun t => cotangentMellinWeight u t * F (cotangentAngle t)
      Integrable J ∧ H u = gammaReal.denominator (2 * u) * ∫ t, J t := by
  let J (u : ℂ) (t : ℝ) := cotangentMellinWeight u t * F (cotangentAngle t)
  have hFD (N : ℕ) : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) F :=
    hF.of_le (by exact_mod_cast (show (↑(N + 1) : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨H, hH, hEq⟩ := gammaRegularizedMellin ℂ (ContinuousLinearMap.id ℂ ℂ) 0
    (fun u => ∫ t, J u t) (fun N => angleNumerator N F)
    (fun N => by simpa only [ContinuousLinearMap.id_apply, add_zero] using
      differentiableOn_angleNumerator N (hFD N))
    (fun N u hu => by
      simpa only [ContinuousLinearMap.id_apply, add_zero, smul_eq_mul] using
        (hasCotangentAmplitude_weight F u).numerator_eq_smul_integral N (hFD N)
          (by simpa only [ContinuousLinearMap.id_apply, add_zero] using hu))
  refine ⟨fun u => (Real.pi : ℂ) ^ u * H u, differentiable_pi_cpow.mul hH, fun u hu => ?_⟩
  refine ⟨(hasCotangentAmplitude_weight F u).integrable hF.continuous hu, ?_⟩
  have h := hEq u (by simpa only [ContinuousLinearMap.id_apply, add_zero] using hu)
  simp only [ContinuousLinearMap.id_apply, add_zero] at h
  change (Real.pi : ℂ) ^ u * H u = gammaReal.denominator (2 * u) * ∫ t, J u t
  rw [h, gammaReal_denominator_eq, show (2 * u) / 2 = u by ring, mul_assoc]

/-- In degree one a trigonometric polynomial with the prescribed half-turn
sign has an entire cotangent integral after multiplication by the real
Tate denominator of that parity. -/
theorem exists_kpLinearCotangentEntire {D : ℕ} {F : ℝ → ℂ} (hF : F ∈ trigPoly D) (p : Fin 2)
    (hp : ∀ θ, F (θ + Real.pi) = (-1 : ℂ) ^ p.val * F θ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ u, 0 < u.re →
      let J := fun t => cotangentMellinWeight u t * F (cotangentAngle t)
      Integrable J ∧ H u = gammaReal.denominator (u + (p.val : ℂ)) * ∫ t, J t := by
  obtain ⟨H, hH, hEq⟩ := exists_differentiable_trigPolyIntegral_of_parity hF p.isLt hp
  let B (u : ℂ) := (Real.pi : ℂ) ^ ((u + (p.val : ℂ)) / 2)
  have hB : Differentiable ℂ B :=
    differentiable_pi_cpow.comp ((differentiable_id.add_const _).div_const _)
  refine ⟨fun u => B u * H u, hB.mul hH, fun u hu => ?_⟩
  let J (t : ℝ) := cotangentMellinWeight u t * F (cotangentAngle t)
  have hJ : HasCotangentAmplitude J F u := hasCotangentAmplitude_weight F u
  refine ⟨hJ.integrable (continuous_of_mem_trigPoly hF) hu, ?_⟩
  change B u * H u = gammaReal.denominator (u + (p.val : ℂ)) * ∫ t, J t
  rw [gammaReal_denominator_eq, (hEq u hu).2, hJ.integral_eq_angleIntegral, mul_assoc]
  rfl

end Langlands.KazhdanPatterson
