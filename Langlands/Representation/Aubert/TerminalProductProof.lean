import Langlands.Representation.Aubert.TerminalProductStatement
import Langlands.Representation.Aubert.TerminalProductConcentration
import Langlands.Representation.Aubert.General.GLTerminalQuotient
import Langlands.Representation.Aubert.General.RationalAubertExactProof
import Langlands.Representation.Aubert.General.RationalAubertFunctorJacquetProof
import Langlands.Representation.Aubert.General.RationalAubertOppositeInductionSelfAdjoint
import Langlands.Representation.Classification.SupercuspidalSupport

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
universe u v

namespace Langlands.Aubert.ActualCutComplex
open GeneralLinear SmoothRep Langlands.Endoscopy.TwistedAubert.GLComplex
open Langlands.Aubert.General.RationalPointFamily

/-- The binary product formula for the ordinary matrix terminal quotients,
with opposite induction expressed by reversing the two factors. -/
theorem terminalProduct : TerminalProductStatement.{u,v} := by
  intro p _ E D
  let := D.topology
  intro a b ha hb A B hA hB S T σ τ hσ hsq hs hτ htq ht
  let i := S.length - 1
  let j := T.length - 1
  have s : SupportAt.{u,v} D A i := ⟨S, σ, hσ, hsq, hs, rfl⟩
  have t : SupportAt.{u,v} D B j := ⟨T, τ, hτ, htq, ht, rfl⟩
  have hAB := binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB
  have hop := rationalAubertOppositeInductionStatement_of_jacquet.{u,v} rationalAubertFunctorJacquet
  let q := Langlands.Aubert.General.RationalPointFamily.GL.binaryTerminalQuotient.{u,v} D ha hb
    rationalAubertExact hop i j (s.concentrated ha hA).1 (t.concentrated hb hB).1 A B hA hB hAB
    (s.productHomology t ha hb hA hB)
  exact s.oppositeEquiv t ha hb hA hB (.inr (IsQuotient.isSubquotient ⟨q.val, q.property⟩))

end Langlands.Aubert.ActualCutComplex
