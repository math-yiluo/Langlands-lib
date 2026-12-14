import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingProof

namespace Langlands.KazhdanPatterson

universe u

/-- At each finite place, the exceptional residues of archimedean compact-finite
sections span an isotypic space of type the local long-intertwiner image. -/
theorem kpThetaFiniteComponentKFinite : KPThetaFiniteComponentKFiniteStatement.{u} :=
  kpThetaFiniteComponentKFiniteReduction.{u}
    kpExceptionalResidueLocalFactorizationKFiniteStatement_holds
    kpExceptionalResidueNonvanishingKFinite

end Langlands.KazhdanPatterson
