import Langlands.Group.GL.InversionRoots
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentPairHolomorphy

/-!
# Normalized exchange of two character segment quotients
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

/-- For two segment quotients of rank-one blocks, the low boundary denominator of the
unnormalized swap suffices for normalized regularity at unseparated endpoints. -/
def DiscreteSeriesCharacterSegmentSwapStatement : Prop :=
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  (∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block ℝ 1) (p : Fin 2 → RealCharacterData)
      (J : Blocks ℝ (segmentBlockShape (fun _ => 0) k)) (a : ℝˣ) (x : Fin 2 → ℂ)
      (P₀ : MeromorphicFamily J (permutedBlocks σ J) id (permutedParameter σ)),
    (∀ i, (η i).IsIrreducibleAdmissible) →
    (∀ i, IsRealLanglandsParameter (η i) [.character (p i)]) →
    (∀ i, IsRealUnitaryDiscreteBlock (.character (p i))) →
    (∀ i, IsSegmentQuotient (J i) (η i) (k i) Nat.one_pos rfl (-(k i : ℝ) / 2)) →
    IsUnnormalizedPresentation (realParameterSystem.selfDualMeasure a) σ J P₀ →
    (∀ t : Fin 2 → ℂ, P₀.den t = segmentPairRegularizer
      (realPairKernel (.character (p 0)) (.character (p 1))) (k 0) (k 1) (t 0 - t 1)) →
    (¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) →
    IsNormalizedHolomorphicAt realParameterSystem a σ J x) ∧
  (∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block ℂ 1) (p : Fin 2 → ComplexCharacterData)
      (J : Blocks ℂ (segmentBlockShape (fun _ => 0) k)) (a : ℂˣ) (x : Fin 2 → ℂ)
      (P₀ : MeromorphicFamily J (permutedBlocks σ J) id (permutedParameter σ)),
    (∀ i, (η i).IsIrreducibleAdmissible) →
    (∀ i, IsComplexLanglandsParameter (η i) [p i]) →
    (∀ i, (p i).exponent.re = 0) →
    (∀ i, IsSegmentQuotient (J i) (η i) (k i) Nat.one_pos rfl (-(k i : ℝ) / 2)) →
    IsUnnormalizedPresentation (complexParameterSystem.selfDualMeasure a) σ J P₀ →
    (∀ t : Fin 2 → ℂ, P₀.den t = segmentPairRegularizer (complexPairKernel (p 0) (p 1))
      (k 0) (k 1) (t 0 - t 1)) →
    (¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) →
    IsNormalizedHolomorphicAt complexParameterSystem a σ J x)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 900000 in
theorem discreteSeriesCharacterSegmentSwap : DiscreteSeriesCharacterSegmentSwapStatement := by
  have hσ := permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  constructor
  · intro k η p J a x P₀ hη hp hunit hJ hP₀ hden hx
    let ds : Fin 2 → List RealBlock := fun i =>
      LeviTensor.realTwistedList (fun _ => .character (p i))
        (fun j => (centeredSegmentOffset (k i) j : ℂ))
    have hds : IsBlockParameters realParameterSystem J ds := fun i =>
      isRealLanglandsParameter_segmentQuotient (hη i) (hp i) (hunit i) (hJ i)
    have hD := realPairKernel_entire_and_ne_zero (.character (p 0)) (.character (p 1))
      (hunit 0).1 (hunit 1).1
    have hswap := @discreteSeriesSegmentPairHolomorphy ℝ _ _ realParameterSystem
      _ (segmentBlockShape (fun _ => 0) k) (Equiv.swap (0 : Fin 2) (1 : Fin 2)) J ds
      a (0 : Fin 2) (1 : Fin 2) (k 0) (k 1)
      (realPairKernel (.character (p 0)) (.character (p 1))) x P₀
    exact hswap hσ hds hP₀ hden (discreteSeriesSegmentPairFactors.1 _ _ _ _) hD.1 hD.2
      (realPairEpsilon_differentiable a _ _) hx
  · intro k η p J a x P₀ hη hp hunit hJ hP₀ hden hx
    let ds : Fin 2 → List ComplexCharacterData := fun i =>
      LeviTensor.complexTwistedList (fun _ => p i)
        (fun j => (centeredSegmentOffset (k i) j : ℂ))
    have hds : IsBlockParameters complexParameterSystem J ds := fun i =>
      isComplexLanglandsParameter_segmentQuotient (hη i) (hp i) (hunit i) (hJ i)
    have hD := complexPairKernel_entire_and_ne_zero (p 0) (p 1) (hunit 0) (hunit 1)
    have hswap := @discreteSeriesSegmentPairHolomorphy ℂ _ _ complexParameterSystem
      _ (segmentBlockShape (fun _ => 0) k) (Equiv.swap (0 : Fin 2) (1 : Fin 2)) J ds
      a (0 : Fin 2) (1 : Fin 2) (k 0) (k 1) (complexPairKernel (p 0) (p 1)) x P₀
    exact hswap hσ hds hP₀ hden (discreteSeriesSegmentPairFactors.2 _ _ _ _) hD.1 hD.2
      (complexPairEpsilon_differentiable a _ _) hx

end Langlands.NormalizedIntertwining.Archimedean
