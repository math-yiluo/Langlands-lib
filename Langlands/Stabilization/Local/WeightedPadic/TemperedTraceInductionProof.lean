import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedProof
import Langlands.Stabilization.Local.WeightedPadic.TemperedInductionReductionProof
import Langlands.Stabilization.Local.TwistedIwasawaProof
import Langlands.Stabilization.Local.InductionEntriesProof
import Langlands.Stabilization.Local.InductionKernelProof
import Langlands.Stabilization.Local.InductionTraceProof

/-! # Normalized induction of twisted tempered traces -/

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion

universe u

/-- A single induced twisted tempered representation realizes the trace
of the normalized constant term on all compact tests. -/
theorem induction : Induction.{u} :=
  inductionReduction Aubert.General.RepresentedParabolic.normalizedExponentAnalyticTempered
    (InductionTrace.inductionTrace TwistedIwasawa.twistedIwasawa
      InductionEntries.inductionEntries InductionKernel.inductionKernel)

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
