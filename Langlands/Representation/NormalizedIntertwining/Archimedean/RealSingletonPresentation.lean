import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentationDenominator
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteCrossingRegularity
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonPermutationDenominator

/-!
# Presentation denominators for real singleton blocks

For real character data, the denominator of the elementary presentation is
the rank-one chart regularizer with the character exponent shifts. Reduced
composition multiplies these factors over the inversions.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean
open BlockShape Geometric

set_option backward.isDefEq.respectTransparency false

/-- The compact-finite functions of the block have the indicated determinant
character, and the character belongs to the underlying smooth block. -/
def HasRealSingletonCharacter (b : Block ℝ 1) (c : RealCharacterData) : Prop :=
  (∀ (v : b.KFinite) g, v.val g = (c.character (Matrix.GeneralLinearGroup.det g) : ℂ) * v.val 1) ∧
    (fun g => (c.character (Matrix.GeneralLinearGroup.det g) : ℂ)) ∈ b.space

/-- Under length-additive composition, a real singleton presentation has
denominator the product of shifted chart regularizers over the inversions. -/
theorem realSingletonPresentation_of_composition {n : ℕ} (μ : AdditiveHaarMeasure ℝ)
    (hcompose : SingletonPresentationComposition μ n HasRealSingletonCharacter)
    (ρ : Blocks ℝ (singletons n)) (c : Fin n → RealCharacterData)
    (hρ : ∀ k, HasRealSingletonCharacter (ρ k) (c k)) (w : Equiv.Perm (Fin n)) :
    ∃ P : MeromorphicFamily ρ (permutedBlocks w ρ) id (permutedParameter w),
      IsUnnormalizedPresentation μ w ρ P ∧
      ∀ s, P.den s = ∏ p ∈ permutationInversions n w,
        RealRankOneMoments.chartRegularizer
          (s p.1 - s p.2 + (c p.1).exponent - (c p.2).exponent) :=
  singletonPresentation_of_adjacent μ HasRealSingletonCharacter
    (fun a b z => RealRankOneMoments.chartRegularizer (z + a.exponent - b.exponent))
    (fun _ρ c hρ _i _j hij =>
      exists_real_adjacentPresentation_with_denominator hij c
        (fun k => (hρ k).1) (fun k => (hρ k).2) μ)
    hcompose ρ c hρ w

/-- A presentation on the singleton refinement of a real block swap has the
crossing denominator on the repeated block parameter. -/
theorem realSingletonPresentation_of_blockSwap {n : ℕ} (B : BlockShape n)
    {i j : Fin B.length} (hij : (j : ℕ) = (i : ℕ) + 1) {d e : RealBlock}
    (c : ∀ k : Fin B.length, Fin (B.size k) → RealCharacterData)
    (hi : (List.ofFn fun a => (c i a).exponent).Perm (realBlockSupport d))
    (hj : (List.ofFn fun a => (c j a).exponent).Perm (realBlockSupport e))
    (μ : AdditiveHaarMeasure ℝ)
    (hcompose : SingletonPresentationComposition μ n HasRealSingletonCharacter)
    (ρ : Blocks ℝ (singletons n))
    (hρ : ∀ p : Fin n, HasRealSingletonCharacter (ρ p)
      (c (blockIndex B p) (B.indexEquiv.symm p).2)) :
    let w := coordinatePerm B (Equiv.swap i j)
    ∃ P : MeromorphicFamily ρ (permutedBlocks w ρ) id (permutedParameter w),
      IsUnnormalizedPresentation μ w ρ P ∧
      ∀ s : Fin B.length → ℂ,
        P.den (fun p => s (blockIndex B p)) = realPairChartDenominator d e (s i - s j) := by
  intro w
  obtain ⟨P, hP, hden⟩ := realSingletonPresentation_of_composition μ hcompose ρ
    (fun p => c (blockIndex B p) (B.indexEquiv.symm p).2) hρ w
  exact ⟨P, hP, fun s => (hden _).trans
    (realPairChartDenominator_eq_refinement B hij (fun k a => (c k a).exponent) hi hj s)⟩

end Langlands.NormalizedIntertwining.Archimedean
