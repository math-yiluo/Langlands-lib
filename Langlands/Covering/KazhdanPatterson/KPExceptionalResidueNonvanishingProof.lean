import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingKFiniteReduction

namespace Langlands.KazhdanPatterson

universe u

/-- The exceptional residue is nonzero on some archimedean compact-finite section. -/
theorem kpExceptionalResidueNonvanishingKFinite :
    KPExceptionalResidueNonvanishingKFiniteStatement.{u} :=
  kpExceptionalResidueNonvanishingKFiniteReduction kpExceptionalGlobalKernelKFinite
    kpEisensteinContinuationKFinite kpExceptionalLongIntertwinerNonvanishingKFinite

/-- The exceptional residue is nonzero on some smooth Eisenstein section. -/
theorem kpExceptionalResidueNonvanishingStatement :
    KPExceptionalResidueNonvanishingStatement.{u} :=
  kpExceptionalResidueNonvanishing_of_kFinite kpExceptionalResidueNonvanishingKFinite

end Langlands.KazhdanPatterson
