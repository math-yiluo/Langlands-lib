import Langlands.Endoscopy.Classification.LeviCharacter
import Langlands.Endoscopy.SimultaneousTransfer.OrdinaryInductionTraceProof

namespace Langlands.Endoscopy.Classification.LocalGroup
open SimultaneousTransfer.ParabolicChart
universe g r

/-- Apply the ordinary character formula on the open subgroup selected by the cut. -/
theorem inductionCharacterOfOrdinary (ht : OrdinaryInductionTraceStatement.{g,r}) :
    InductionCharacterStatement.{g,r} := by
  intro L H C σ h hi f
  let := C.lc
  let := C.na
  let := C.sc
  let := C.lcM
  let := C.haarM
  exact ht C.decomp C.closedU C.unimodular C.chart (Cut.measure L H) C.dm
    C.inclusion C.embedding C.radical C.iwasawa C.half σ h hi (Cut.test L H f) (C.constant f)
    (fun _ => rfl)

/-- The character of normalized induction evaluates the Levi character on the constant term. -/
theorem inductionCharacter : InductionCharacterStatement.{g,r} :=
  inductionCharacterOfOrdinary ordinaryInductionTrace

end Langlands.Endoscopy.Classification.LocalGroup
