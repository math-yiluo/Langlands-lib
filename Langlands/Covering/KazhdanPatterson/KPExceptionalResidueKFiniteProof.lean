import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteFromInputs
import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteProof

/-! # The exceptional residues on compact-finite sections -/

namespace Langlands.KazhdanPatterson

universe u

/-- The normalized exceptional residues exist, are smooth metaplectic forms, and commute
with right translation whenever the section and its translate are compact-finite. -/
theorem kpExceptionalResidueKFinite : KPExceptionalResidueKFiniteStatement.{u} :=
  kpExceptionalResidueKFiniteStatement_of_inputs
    kpEisensteinLimitEquivarianceKFinite.{u}
    kpExceptionalConstantTermHolomorphyKFinite.{u}
    kpEisensteinConstantTermPrincipleKFinite.{u, u}

end Langlands.KazhdanPatterson
