import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof

namespace Langlands.KazhdanPatterson

universe u

/-- Local factorization of the exceptional residue on archimedean compact-finite
sections at each finite place. -/
theorem kpExceptionalResidueLocalFactorizationKFiniteStatement_holds :
    KPExceptionalResidueLocalFactorizationKFiniteStatement.{u} :=
  kpExceptionalResidueLocalFactorizationKFinite_of_inputs.{u}
    kpExceptionalGlobalKernelKFinite kpEisensteinContinuationKFinite

end Langlands.KazhdanPatterson
