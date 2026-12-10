import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentPairHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentPairFlatIntegral

/-!
# Boundary denominator for the determinant-character swap

Scalar continuation on flat sections gives an unnormalized presentation for the
swap, with the low boundary product as its denominator.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open Langlands.LocalFactor.Archimedean

/-- The unnormalized swap of two determinant characters admits the low boundary
product as its denominator. -/
def CharacterPairBoundaryPresentationFor {K : Type} [RCLike K] [MeasurableSpace K]
    (r t : ℕ) (p q : Kˣ →* ℂˣ) (D : ℂ → ℂ) : Prop :=
  ∀ (π : Blocks K (blockShape r t)),
    (∀ i (v : (π i).KFinite) g, v.val g =
      (twoBlockDeterminantCharacters (r := r) (t := t) p q i g : ℂ) * v.val 1) →
    ∀ (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure]
      (U : MeromorphicFamily π (permutedBlocks swapBlocks π) id (permutedParameter swapBlocks)),
      IsUnnormalizedPresentation μ swapBlocks π U →
      (∀ i, IsAdmissibleGKModule ((permutedBlocks swapBlocks π) i).gkRep) →
      ∃ P : MeromorphicFamily π (permutedBlocks swapBlocks π) id (permutedParameter swapBlocks),
        IsUnnormalizedPresentation μ swapBlocks π P ∧
          P.den = fun s => segmentPairRegularizer D r t (s (0 : Fin 2) - s (1 : Fin 2))

/-- Low boundary presentations for tempered sign and angular characters. -/
def CharacterPairBoundaryPresentationStatement : Prop :=
  (∀ (p q : RealCharacterData) (r t : ℕ),
    p.exponent.re = 0 → q.exponent.re = 0 →
    CharacterPairBoundaryPresentationFor r t p.character.toMonoidHom q.character.toMonoidHom
      (realPairKernel (.character p) (.character q))) ∧
  (∀ (p q : ComplexCharacterData) (r t : ℕ),
    p.exponent.re = 0 → q.exponent.re = 0 →
    CharacterPairBoundaryPresentationFor r t p.character.toMonoidHom q.character.toMonoidHom
      (complexPairKernel p q))

private theorem boundaryPresentation_of_openCell {K : Type} [RCLike K] [MeasurableSpace K]
    (r t : ℕ) (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ)
    (hcont : SegmentPairProductOpenCellFor r t p q shift D) (hDd : Differentiable ℂ D)
    (hD : ∀ z, 0 < z.re → D z ≠ 0) : CharacterPairBoundaryPresentationFor r t p q D := by
  intro π hχ μ hμ U hU hadm
  obtain ⟨c, h⟩ := segmentPairProductFlatIntegral r t p q shift D hcont π hχ μ
  have hσ : permutationInversions (blockShape r t).length swapBlocks = {((0 : Fin 2), (1 : Fin 2))} :=
    permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  exact discreteSeriesSegmentPairContinuation μ (0 : Fin 2) (1 : Fin 2) r t D U hσ hDd hD hU hadm
    ⟨c, fun f k m => h f ((permutedShape (blockShape r t) swapBlocks).leviEmbedding K m * k.val)⟩

theorem characterPairBoundaryPresentation : CharacterPairBoundaryPresentationStatement := by
  constructor
  · intro p q r t hp hq
    have hD := realPairKernel_entire_and_ne_zero (.character p) (.character q)
      (by simpa only [realBlockExponent] using hp) (by simpa only [realBlockExponent] using hq)
    exact boundaryPresentation_of_openCell r t _ _ _ _ (characterPairOpenCell.1 p q r t) hD.1 hD.2
  · intro p q r t hp hq
    have hD := complexPairKernel_entire_and_ne_zero p q hp hq
    exact boundaryPresentation_of_openCell r t _ _ _ _ (characterPairOpenCell.2 p q r t) hD.1 hD.2

end Langlands.NormalizedIntertwining.Archimedean
