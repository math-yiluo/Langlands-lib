import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentRangeReduction
import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapDischarge
import Langlands.Representation.NormalizedIntertwining.SegmentRunRangeAssembly

/-!
# Proof of the reduction of step 2 of MW §I.8 (ii) for square-integrable blocks

From the cocycle relation, holomorphy on tempered blocks, holomorphy for unlinked Speh pairs and
the Langlands quotient images: the argument over arrangements of segment runs
(`segmentRange_of_swapMoves`) with the segment datum of the Speh parameters of the blocks, whose
exchange moves are discharged by `segmentRunSwap_of_unlinked`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

set_option maxHeartbeats 4000000 in
/-- The range equality of step 2, from the normalized cocycle relation, holomorphy on tempered
blocks, holomorphy for unlinked Speh pairs and the Langlands quotient images. -/
theorem squareIntegrableSegmentRangeReduction :
    SquareIntegrableSegmentRangeReductionStatement.{uF, uV} := by
  intro hcoc htemp hUnl hL p _ F ψ ν m n k π hπ J hJ w' t
  dsimp only
  intro ha hc A₂ A₃ hA₂ hA₃
  have hπ' : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧
          F.canonicalTopologicalData.IsSquareIntegrable (π i).representation := by
    intro i
    let := F.canonicalTopologicalData.topology
    exact ⟨(hπ i).1, Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F
        F.canonicalTopologicalData _ (π i).isSmooth (hπ i).1, (hπ i).2.1, (hπ i).2.2⟩
  obtain ⟨Qi, hQi, hQv⟩ := exists_itemPresentations.{uF, uV} ψ ν n π hcoc htemp hπ'
  choose Δ hΔ ρ hhead hρ hρu using fun i =>
    Classification.exists_segmentHead_unitaryMidpointBase_of_isSquareIntegrable F
      F.canonicalTopologicalData (n i + 1) (Nat.succ_pos _) (π i) (hπ i).1 (hπ i).2.2
  exact segmentRange_of_swapMoves.{uF, uV} ψ ν n k π Qi w' hcoc htemp hπ' hQi hQv t ha hc
    (spehSegmentData k t Δ ρ) rfl (fun _ => rfl)
    (fun L R x y hnl hne hA hA' => segmentRunSwap_of_unlinked.{uF, uV} ψ ν n π Qi hcoc htemp hUnl hL
      hπ' hQi hQv k t Δ hΔ ρ hρ hρu hhead w'⁻¹ ha L R x y hnl hne hA hA')
    A₂ hA₂ A₃ hA₃

end Langlands.NormalizedIntertwining
