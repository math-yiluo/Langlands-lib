import Langlands.BaseChange.TwistedPaleyWienerReduction
import Langlands.BaseChange.TwistedLeviGoodRestrictionProof
import Langlands.BaseChange.TwistedLeviInducedSpanProof
import Langlands.BaseChange.TwistedLeviInductionTransferProof
import Langlands.BaseChange.TwistedLeviTraceGoodProof
import Langlands.BaseChange.TwistedPseudoCoefficientSeparationReduction
import Langlands.BaseChange.TwistedPseudoCoefficientSpectrumSplitting

/-!
# Twisted trace Paley–Wiener from Jacquet descent and the discrete case

Of the six Levi-product inputs of `twistedTracePaleyWiener_of_inputs`, the induction
transfer, the restriction of good forms, the span of induced traces and the trace-form
input are proved theorems. This module applies them, so the twisted trace Paley–Wiener
theorem and the existence of twisted pseudo-coefficients follow from the Jacquet descent
identity and the discrete case on Levi products alone.
-/

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

universe u v z

/-- The Jacquet descent identity and the discrete twisted trace Paley–Wiener theorem on the
Levi products of `GL_n(E)` imply the twisted trace Paley–Wiener theorem for `GL_n(E)`, at the
same field, extension and carrier universes. -/
def TwistedPaleyWienerLeviReductionStatement : Prop :=
  TwistedLeviJacquetDescentStatement.{u, v, z} →
    TwistedLeviDiscretePaleyWienerStatement.{u, v, z} →
      TwistedTracePaleyWienerStatement.{u, v, z}

/-- The four proved Levi inputs discharge the corresponding premises of
`twistedTracePaleyWiener_of_inputs`. -/
theorem twistedTracePaleyWiener_of_jacquetDescent_discrete
    (hJ : TwistedLeviJacquetDescentStatement.{u, v, z})
    (hD : TwistedLeviDiscretePaleyWienerStatement.{u, v, z}) :
    TwistedTracePaleyWienerStatement.{u, v, z} :=
  twistedTracePaleyWiener_of_inputs twistedLeviInductionTransfer hJ hD
    twistedLeviGoodRestriction twistedLeviInducedSpan twistedLeviTraceGood

/-- The reduction holds at arbitrary independent universes. -/
theorem twistedPaleyWienerLeviReduction : TwistedPaleyWienerLeviReductionStatement.{u, v, z} :=
  twistedTracePaleyWiener_of_jacquetDescent_discrete

/-- With the proved splitting of the twisted spectrum at a σ-discrete orbit, the same two
Levi inputs give twisted pseudo-coefficients for the supplied Haar measure. -/
theorem twistedPseudoCoefficientExistence_of_jacquetDescent_discrete
    (hJ : TwistedLeviJacquetDescentStatement.{u, v, z})
    (hD : TwistedLeviDiscretePaleyWienerStatement.{u, v, z}) :
    TwistedPseudoCoefficientExistenceStatement.{u, v, z} :=
  twistedPseudoCoefficientExistence_of_spectrumSplitting
    (twistedTracePaleyWiener_of_jacquetDescent_discrete hJ hD)
    twistedPseudoCoefficientSpectrumSplitting

end Langlands.BaseChange.TwistedLeviPaleyWiener
