import Langlands.BaseChange.TwistedPaleyWienerReduction
import Langlands.BaseChange.TwistedLeviInductionTransferProof
import Langlands.BaseChange.TwistedLeviJacquetDescentProof
import Langlands.BaseChange.TwistedLeviDiscretePaleyWienerProof
import Langlands.BaseChange.TwistedLeviGoodRestrictionProof
import Langlands.BaseChange.TwistedLeviInducedSpanProof
import Langlands.BaseChange.TwistedLeviTraceGoodProof

/-!
# The twisted trace Paley–Wiener theorem for `GL_n` over a cyclic extension

`twistedTracePaleyWiener` proves `TwistedTracePaleyWienerStatement` with its three universe
parameters free (Rogawski 1988, Proposition 11.2; Henniart–Lemaire 2011, II.5.7). It applies
the Levi-product reduction `TwistedLeviPaleyWiener.twistedTracePaleyWienerOfLeviInputs` to the
six proved Levi-product inputs. See the paired Markdown.
-/

namespace Langlands.BaseChange

open TwistedLeviPaleyWiener

universe u v z

/-- The twisted trace Paley–Wiener theorem for `GL_n(E)`, `E/F` cyclic with automorphism `σ`
(Rogawski 1988, Proposition 11.2): a compactly dominated linear functional on the twisted
distributions that is regular on σ-induced families is the twisted trace functional of a
single test function. The proof feeds the induction transfer, Jacquet descent, the discrete
case, restriction of good forms, the span of induced traces and closure of good forms under
subtracting a test evaluation, all on Levi products, into the Levi-product reduction. -/
theorem twistedTracePaleyWiener : TwistedTracePaleyWienerStatement.{u, v, z} :=
  twistedTracePaleyWienerOfLeviInputs
    ⟨twistedLeviInductionTransfer, twistedLeviJacquetDescent, twistedLeviDiscretePaleyWiener,
      twistedLeviGoodRestriction, twistedLeviInducedSpan, twistedLeviTraceGood⟩

end Langlands.BaseChange
