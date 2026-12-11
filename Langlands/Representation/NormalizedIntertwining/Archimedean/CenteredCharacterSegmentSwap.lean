import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentCharacterEvaluation
import Langlands.Representation.NormalizedIntertwining.Archimedean.CharacterSegmentBoundaryPresentation

/-! # Regularity of normalized swaps of centered rank-one segment quotients -/


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open Langlands.LocalFactor.Archimedean

/-- The normalized swap of two centered rank-one segment quotients is regular
at unseparated endpoints, over the real or complex field. -/
def CenteredCharacterSegmentSwapStatement : Prop :=
  (∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block ℝ 1) (p : Fin 2 → RealCharacterData)
      (J : Blocks ℝ (segmentBlockShape (fun _ => 0) k)) (a : ℝˣ) (x : Fin 2 → ℂ),
    (∀ i, (η i).IsIrreducibleAdmissible) →
    (∀ i, IsRealLanglandsParameter (η i) [.character (p i)]) →
    (∀ i, IsRealUnitaryDiscreteBlock (.character (p i))) →
    (∀ i, IsSegmentQuotient (J i) (η i) (k i) Nat.one_pos rfl (-(k i : ℝ) / 2)) →
    (¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) →
    IsNormalizedHolomorphicAt realParameterSystem a swapBlocks J x) ∧
  (∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block ℂ 1) (p : Fin 2 → ComplexCharacterData)
      (J : Blocks ℂ (segmentBlockShape (fun _ => 0) k)) (a : ℂˣ) (x : Fin 2 → ℂ),
    (∀ i, (η i).IsIrreducibleAdmissible) →
    (∀ i, IsComplexLanglandsParameter (η i) [p i]) →
    (∀ i, (p i).exponent.re = 0) →
    (∀ i, IsSegmentQuotient (J i) (η i) (k i) Nat.one_pos rfl (-(k i : ℝ) / 2)) →
    (¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) →
    IsNormalizedHolomorphicAt complexParameterSystem a swapBlocks J x)

theorem centeredCharacterSegmentSwap : CenteredCharacterSegmentSwapStatement := by
  constructor
  · intro k η p J a x hη hp hunit hJ hx
    exact characterSegmentBoundaryPresentation.1 k η p J a x hη hp hunit hJ
      (fun i => centeredSegmentCharacterEvaluation.1 (k i) (η i) (p i) (J i)
        (hη i) (hp i) (hunit i) (hJ i)) hx
  · intro k η p J a x hη hp hunit hJ hx
    exact characterSegmentBoundaryPresentation.2 k η p J a x hη hp hunit hJ
      (fun i => centeredSegmentCharacterEvaluation.2 (k i) (η i) (p i) (J i)
        (hη i) (hp i) (hunit i) (hJ i)) hx

end Langlands.NormalizedIntertwining.Archimedean
