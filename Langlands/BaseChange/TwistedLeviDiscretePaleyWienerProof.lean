import Langlands.BaseChange.TwistedLeviDiscretePaleyWienerReduction
import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction
import Langlands.BaseChange.TwistedLeviJacquetMackeyReduction
import Langlands.BaseChange.TwistedLeviAssociatedInductionProof
import Langlands.BaseChange.TwistedJacquetTraceRealizationProof

/-! # The discrete case of the twisted trace Paley–Wiener theorem on Levi products of `GL_n`

`twistedLeviDiscretePaleyWiener` proves `TwistedLeviDiscretePaleyWienerStatement` with all three
universe parameters free (Rogawski 1988, Propositions 9.1, 10.1 and 11.2). See the paired
Markdown. -/

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

/-- The discrete case of the twisted trace Paley–Wiener theorem on Levi products of `GL_n` over
a cyclic extension (Rogawski 1988, Proposition 9.1 and the discrete step of the proof of
Proposition 11.2): a compactly dominated functional on the twisted distributions of `M_B`,
regular on σ-induced families and zero on the proper twisted induction span, is the twisted
trace functional of one test function.

The proof combines single-`GL` twisted Jacquet trace realization (Proposition 7.1), its
extension to Levi products, and the Mackey relations obtained from the associated-Levi
induction identity, in `twistedLeviDiscretePaleyWienerReduction`. -/
theorem twistedLeviDiscretePaleyWiener.{u', v', z'} :
    TwistedLeviDiscretePaleyWienerStatement.{u', v', z'} :=
  twistedLeviDiscretePaleyWienerReduction
    (twistedLeviJacquetTraceRealizationReduction twistedJacquetTraceRealization)
    (twistedLeviJacquetMackeyReduction twistedLeviAssociatedInduction
      twistedLeviAssociatedInduction.{u', v', max v' z'})

end Langlands.BaseChange.TwistedLeviPaleyWiener
