import Langlands.Representation.Classification.SquareIntegrableGenericityProof
import Langlands.Representation.Classification.UnitaryElementaryParameters
import Langlands.Representation.NormalizedIntertwining.GenericSegmentInputs

/-! Specialization of the generic segment diagram to square-integrable blocks. -/

namespace Langlands.NormalizedIntertwining

open Classification GeneralLinear HarmonicAnalysis

universe uF uV

set_option maxHeartbeats 1500000 in
/-- Square-integrable blocks give the generic diagram with `ε = 1`, by
presenting each base representation as a one-block product at zero. -/
theorem squareIntegrableSegmentDiagram_of_generic
    (hGeneric : GenericSegmentDiagramStatement.{uF, uV}) :
    SquareIntegrableSegmentDiagramStatement.{uF, uV} := by
  intro p _ F ψ ν m n k δ hδ
  let T := F.canonicalTopologicalData
  let := T.topology
  have hgen (i : Fin m) : Whittaker.IsGeneric ψ (n i) (δ i).representation ∧
      IsUnitarizable (δ i).representation :=
    ⟨squareIntegrableGenericity F T (n i) (δ i) (hδ i).1 (hδ i).2.2 (hδ i).2.1 ψ, (hδ i).2.1⟩
  refine hGeneric p F ψ ν m n k δ hgen 1 le_rfl (fun i => ?_)
  let r := n i + 1
  have hr : 0 < r := Nat.succ_pos _
  exact ⟨CuspidalSupport.LeviAdmissibility.oneBlock r hr, singletonUnitaryBlocks F T hr (δ i),
    fun _ => 0, fun _ => hδ i, fun _ => by norm_num, ⟨(singletonUnitaryProductIso F T hr (δ i)).symm⟩⟩

end Langlands.NormalizedIntertwining
