import Langlands.BaseChange.TwistedJacquetTraceRealizationProof
import Langlands.BaseChange.TwistedLeviAssociatedInductionProof
import Langlands.BaseChange.TwistedLeviDiscretePaleyWienerReduction
import Langlands.BaseChange.TwistedLeviJacquetDescentAssembly
import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction
import Langlands.BaseChange.TwistedLeviMackeyRelations
import Langlands.BaseChange.TwistedPaleyWienerLeviReduction

/-!
# Existence of twisted pseudo-coefficients

Proof of `Langlands.BaseChange.TwistedPseudoCoefficientExistenceStatement`
(Henniart–Lemaire 2011, II.5.13, Proposition; Arthur–Clozel 1989, Chapter 1, Corollary 2.10)
for a cyclic extension `E/F` of a characteristic-zero nonarchimedean local field, by the twisted
trace Paley–Wiener theorem on `GL_n(E)` and the splitting of the twisted spectrum at a
σ-discrete orbit. See the paired Markdown.
-/

namespace Langlands.BaseChange

open TwistedLeviPaleyWiener

universe u v uW

/-- Twisted pseudo-coefficients exist for every σ-discrete series representation of `GL_n(E)`,
every central character, every σ-intertwiner and every Haar measure. -/
theorem twistedPseudoCoefficientExistence :
    TwistedPseudoCoefficientExistenceStatement.{u, v, uW} :=
  have hR : TwistedLeviJacquetTraceRealizationStatement.{u, v, uW} :=
    twistedLeviJacquetTraceRealization_of_single twistedJacquetTraceRealization
  have hM : TwistedLeviJacquetMackeyStatement.{u, v, uW} :=
    twistedLeviJacquetMackey_of_associatedInduction twistedLeviAssociatedInduction
      twistedLeviAssociatedInduction
  twistedPseudoCoefficientExistence_of_jacquetDescent_discrete
    (twistedLeviJacquetDescent_of_prerequisites hR hM)
    (twistedLeviDiscretePaleyWiener_of_jacquet_prerequisites hR hM)

end Langlands.BaseChange
