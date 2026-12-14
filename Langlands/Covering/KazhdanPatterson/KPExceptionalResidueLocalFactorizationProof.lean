import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationViaAverages

namespace Langlands.KazhdanPatterson

universe u

/-- Local factorization of the exceptional residue at a finite place. -/
theorem kpExceptionalResidueLocalFactorization :
    KPExceptionalResidueLocalFactorizationStatement.{u} :=
  kpExceptionalResidueLocalFactorizationViaAverages.{u} kpExceptionalGlobalKernelKFinite.{u}

end Langlands.KazhdanPatterson
