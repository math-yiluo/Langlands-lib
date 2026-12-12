import Batteries.Tactic.OpenPrivate
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealAdjacentHalfPlanePresentation

/-! # Parity denominators for real singleton intertwiners -/

noncomputable section

open MeasureTheory Set
open scoped TensorProduct Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
  BlockShape RealBlockRotation RealRankOneMoments
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {i j : Fin n}

open private real_singleton_angleIntegral from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedSwap

/-- The real singleton swap agrees with the integral on the strict half-plane
and has the reciprocal Gamma denominator for the sum of the two inducing parities. -/
theorem exists_real_adjacentHalfPlanePresentation_of_parity (hij : j.val = i.val + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℝ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      (∀ s : Fin n → ℂ, 0 < (s i - s j + (d i).exponent - (d j).exponent).re →
        P.IsRegularAt s ∧ IsIntertwiningIntegral μ (adjacentPerm i j) π s (P.value s)) ∧
      P.den = fun s => parityRegularizer ((d i).parity + (d j).parity).val
        (s i - s j + (d i).exponent - (d j).exponent) :=
  exists_real_adjacentHalfPlanePresentation_of_angleIntegral hij d hχ hχmem μ
    (parityRegularizer ((d i).parity + (d j).parity).val) (differentiable_parityRegularizer _)
    (fun z hz => parityRegularizer_ne_zero (by positivity)) (real_singleton_angleIntegral hij d hχ)

end Langlands.NormalizedIntertwining.Archimedean
