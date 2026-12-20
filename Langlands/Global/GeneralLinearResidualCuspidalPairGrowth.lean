import Langlands.Global.GeneralLinearResidualInversionLineNormalization
import Langlands.Global.GeneralLinearResidualDatumPairReduction

/-! # Growth at infinity for cuspidal pairs and the reduction to repeated labels -/
noncomputable section
open NumberField Langlands.Automorphic
open scoped Classical NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.CuspidalPairEisenstein
open InfinitePlaceFamily Langlands.Archimedean Langlands.NormalizedIntertwining
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection
open Langlands.ComplexAnalysis

variable {F : Type} [Field F] [NumberField F] {r t : ℕ}

/-- The two-block parameter is a common inversion line. -/
theorem swap_commonInversionLine (r t : ℕ) :
    IsCommonInversionLine LocalJacquet.swapBlocks (placeParameter r t) := by
  intro z ij hij
  have hj : ij ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) := by
    rw [← permutationInversions_blockSwap]
    exact hij
  rw [Finset.mem_singleton.mp hj]
  exact placeParameter_sub z

/-- At every infinite place the unnormalized estimate and the scalar estimates
imply growth of the sign-translated normalized compact evaluations. -/
theorem blockSwapArchimedeanQuotientGrowth
    {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
    {a : ∀ i : Index F, (placeField i)ˣ}
    {ds : ∀ i : Index F, Fin 2 → List (standardPlaceSystem i).Param}
    {P₀ P : ∀ i, MeromorphicFamily (B' := permutedShape (blockShape r t) LocalJacquet.swapBlocks)
      (π i) (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)}
    (hπ : ∀ i j, (π i j).IsIrreducibleAdmissible)
    (h : ∀ i, IsNormalizedPresentationWith (standardPlaceSystem i) (a i)
      (B := blockShape r t) LocalJacquet.swapBlocks (π i) (ds i) (P₀ i) (P i)) :
    HasBlockSwapArchimedeanQuotientGrowth (π := π) P := by
  intro i x k m
  have hb : HasPairFactorStripBounds (standardPlaceSystem i) (a i) := by
    cases i with
    | inl v => exact real_pairFactorStripBounds _
    | inr v => exact complex_pairFactorStripBounds _
  have hg : HasInversionLineGrowth (B := blockShape r t) LocalJacquet.swapBlocks (π i) (P₀ i) := by
    cases i with
    | inl v =>
      exact real_inversionLineGrowth (B := blockShape r t) (σ := LocalJacquet.swapBlocks)
        (hπ (.inl v)) (h (.inl v)).2.1
    | inr v =>
      exact complex_inversionLineGrowth (B := blockShape r t) (σ := LocalJacquet.swapBlocks)
        (hπ (.inr v)) (h (.inr v)).2.1
  let u (z : ℂ) := blockScalarTranslation (LocalJacquet.swapSigns (placeField i) t)
    (flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
      (placeParameter r t 0) (placeParameter r t z) x)
  have hu (z : ℂ) : compactRestriction (u z) = compactRestriction (u 0) :=
    (compactRestriction_blockScalarTranslation_flatTransport (π := π) i z x).trans
      (compactRestriction_blockScalarTranslation_flatTransport (π := π) i 0 x).symm
  exact (h i).inversionLineGrowth hb hg (swap_commonInversionLine r t)
    differentiable_placeParameter u hu k m

variable [CompactSpace (AdeleQuotient F)]

/-- Every choice of additive character units gives the required estimates for the
standard blocks of the cuspidal pair. -/
theorem standardBlockSwapArchimedeanGrowth (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ) :
    HasStandardBlockSwapArchimedeanGrowth T T' aR aC := by
  intro bR bR' bC bC' hbC hbC' hR hC dR dC P₀ P h
  refine blockSwapArchimedeanQuotientGrowth (r := r) (t := t)
    (π := standardPairBlocks bR bR' bC bC' hbC hbC') (a := standardPlaceUnits aR aC)
    (ds := standardPlaceParams dR dC) (P₀ := P₀) (P := P) ?_ h
  rintro (v | v)
  · exact realStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v
      (hR v).1 (hR v).2
  · exact complexStandardPairBlocks_isIrreducibleAdmissible T (dualRealization T') v
      (hC v).1 (hC v).2

end Langlands.Global.CuspidalPairEisenstein

namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairEisenstein Langlands.Automorphic.DiscreteHeckeIsolation

/-- The common archimedean growth input for the two-block continuation and
higher ordered inversion estimates. -/
theorem cuspidalPairGrowth (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] :
    HasCuspidalPairGrowth F := fun _ _ T T' _ _ =>
  ⟨1, 1, standardBlockSwapArchimedeanGrowth T T' 1 1⟩

/-- The repeated-label contour jump identity in all ranks and over all number fields. -/
def AllRepeatedDatumJumps : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ),
    HasRepeatedDatumJumps K n

/-- The Speh datum assertion follows from the contour jump identity for repeated labels. -/
theorem residualSpehDatum_of_repeatedJumps (hj : AllRepeatedDatumJumps) :
    GeneralLinearResidualSpehDatumStatement :=
  residualSpehDatum_of_growth_and_repeatedJumps cuspidalPairGrowth hj

end Langlands.Global.GeneralLinearResidual
