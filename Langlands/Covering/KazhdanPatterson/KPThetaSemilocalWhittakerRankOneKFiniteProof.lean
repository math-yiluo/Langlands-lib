import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteProof

/-! # Semilocal Whittaker rank one on compact-finite sections -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

universe u

/-- **Rank one of the semilocal Whittaker coefficient on compact-finite sections.**
For the exceptional residue on sections finite under the archimedean compact
subgroup, the Whittaker coefficients of all intertwiners from the tensor product at
a finite set of places are multiples of one linear form on that tensor product. -/
theorem kpThetaSemilocalWhittakerRankOneKFinite :
    KPThetaSemilocalWhittakerRankOneKFiniteStatement.{u} :=
  kpThetaSemilocalWhittakerRankOneKFinite_of_inputs
    (kpThetaFiniteComponentKFiniteReduction
      kpExceptionalResidueLocalFactorizationKFiniteStatement_holds
      kpExceptionalResidueNonvanishingKFinite)
    kpExceptionalResidueKFinite
    kpThetaSphericalWhittakerRankOneKFinite

end Langlands.KazhdanPatterson
