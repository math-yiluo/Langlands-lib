import Langlands.Representation.NormalizedIntertwining.Archimedean.RealAngleTransform
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentIntegral

/-!
# Frobenius comparison for a convergent real singleton swap

For an input in both the standard-module realization and the singleton
induction, the convergent intertwining integral agrees on the compact
subgroup with the Frobenius map after scalar multiplication.
-/

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open BlockShape RealBlockRotation RealBlockFourierFinite RealBlockMultiplier
  RealBlockFrobeniusMap RealRankOneFourier

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- The scalar of the lowest Fourier mode for the real singleton integral with the
specified Haar measure. -/
def realCharacterSwapScalar (μ : AdditiveHaarMeasure ℝ) (ε : ℕ) (u : ℂ) : ℂ :=
  (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ) *
    (Complex.I ^ ε * (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1)))

/-- A convergent real singleton swap and the generic Frobenius map have the same compact
evaluations on a common input, up to the lowest-mode scalar of the integral. -/
theorem real_adjacentIntegral_value_eq_blockFrobMap_on_compact {n : ℕ} {i j : Fin n}
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : AdditiveHaarMeasure ℝ)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (s : Fin n → ℂ) {u : ℂ} (hu₀ : u = s i - s j + (d i).exponent - (d j).exponent)
    (hu : 0 < u.re) {ds es : List RealBlock} {ε : ℕ} (hε : ε < 2) {σ : ℂ}
    (h : IsBlockFrobData n ds es i.val (ε : ℤ) σ (genericMultiplier u (ε : ℤ)))
    (f : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n))
    (hf : f.val ∈ inducedKFinite π s)
    {A} (hA : IsIntertwiningIntegral (F := ℝ) (B := singletons n) μ (Equiv.swap i j) π s A)
    (g : Langlands.GeneralLinear n ℝ) (hg : g ∈ unitaryCompact ℝ n) :
    (A.val (⟨f.val, hf⟩ : inducedKFinite π s)).val g =
      realCharacterSwapScalar μ ε u * (blockFrobMap h f).val g := by
  let F (θ : ℝ) := f.val (blockRotation n i θ * g)
  let ff : inducedKFinite π s := ⟨f.val, hf⟩
  obtain ⟨D, hD⟩ := exists_trigPoly_of_mem_kFiniteVectors h.lt
    (contMDiff_of_mem_realStandardModule f.2.1).continuous f.2.2
  have hW : IntegrableOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * F θ) (Ioo 0 Real.pi) := by
    simpa only [add_zero] using (angleTransform_trigPoly hu (hD g hg)).1 0
  have hchart (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
      f.val (adjacentSignedChart ℝ i j (by omega) (RealSwapLandingRankOne.cotan θ) * g) =
        (Real.sin θ : ℂ) ^ (u + 1) * F θ := by
    rw [hu₀]
    exact eval_adjacentSignedChart_real d hχ hij ff g (RealSwapLandingRankOne.sin_pos_of_mem_Ioo hθ)
  obtain ⟨_, hI⟩ := real_adjacentSwapIntegral_eq_angleIntegral hij μ f.val g u hchart hW
  have hAf := (hA ff g).2
  change (∫ x, adjacentSwapIntegrand ℝ i j f.val g x ∂(Measure.pi fun _ => μ.measure)) =
    (A.val ff).val g at hAf
  have hangle := congrFun (angleTransform_rotation_eq_blockFrobMap hu hε h f hg) 0
  simp only [angleTransform, add_zero, Pi.smul_apply, smul_eq_mul, blockRotation_zero,
    one_mul] at hangle
  change (A.val ff).val g = _
  rw [← hAf, hI, hangle, realCharacterSwapScalar]
  ring

end Langlands.NormalizedIntertwining.Archimedean
