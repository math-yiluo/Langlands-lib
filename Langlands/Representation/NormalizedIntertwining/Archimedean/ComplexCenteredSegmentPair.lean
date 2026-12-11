import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredCharacterSegmentSwapIsomorphism
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointEndpointReduction

/-! # The complex discrete-series segment diagram at a point -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private orderedImageInclusion_of_endpointPairs from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointEndpointReduction

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The swapped product of two complex centered segment quotients surjects onto
  the original product when their shifted endpoints are unseparated. -/
theorem complexCenteredSegmentPairReverseSwap :
    CenteredSegmentPairReverseSwapFor ℂ complexParameterSystem := by
  intro n k δ J x hδ hJ hx
  have hn : n = fun _ => 0 := by
    funext i
    obtain ⟨_, p, hp, _⟩ := (hδ i).2
    change IsComplexLanglandsParameter (δ i) [p] at hp
    have hlen := hp.1
    simp only [List.length_singleton] at hlen
    omega
  subst n
  obtain ⟨hreg, hbij⟩ := centeredCharacterSegmentSwapIsomorphism.2 k δ (1 : ℂˣ) x _ rfl J
    ⟨hδ, hJ⟩ hx
  obtain ⟨P, hP, hPx⟩ := hreg
  let A := P.value x
  have hA : IsNormalizedValue complexParameterSystem (1 : ℂˣ)
      (B := segmentBlockShape (fun _ => 0) k) swapBlocks J x A :=
    ⟨P, hP, hPx, rfl⟩
  let E := LinearEquiv.ofBijective A.val (hbij A hA)
  exact ⟨⟨E.symm.toLinearMap, LeviTensor.symm_mem_coefficientIntertwiners E A.property⟩,
    E.symm.surjective⟩

/-- Products of two complex centered segment quotients with unseparated shifted
  endpoints are irreducible. -/
theorem complexDiscreteSeriesEndpointPairIrreducibility :
    DiscreteSeriesEndpointPairIrreducibilityFor ℂ complexParameterSystem :=
  centeredSegmentPairQuotientReduction.2
    (centeredSegmentPairInduction.2 complexCenteredSegmentPairReverseSwap)

/-- The complex case of the image equality and holomorphy at the point in
  Mœglin–Waldspurger, Lemma I.8 (ii). -/
def ComplexDiscreteSeriesSegmentDiagramAtPointStatement : Prop :=
  DiscreteSeriesSegmentDiagramAtPointFor ℂ complexParameterSystem

theorem complexDiscreteSeriesSegmentDiagramAtPoint :
    ComplexDiscreteSeriesSegmentDiagramAtPointStatement :=
  complexDiscreteSeriesPointReduction complexDiscreteSeriesSegmentRealization
    (orderedImageInclusion_of_endpointPairs discreteSeriesInversionHalfPlane.1
      restrictedCocycle.2 discreteSeriesRestrictedValue.2 discreteSeriesCenterStripRange.2
      complexDiscreteSeriesEndpointPairIrreducibility)

end Langlands.NormalizedIntertwining.Archimedean
