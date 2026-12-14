import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermHolomorphyKFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteProof

namespace Langlands.KazhdanPatterson

universe u

/-- Holomorphy of the L-normalized Eisenstein series for sections finite under the
archimedean compact subgroup, as in Kazhdan–Patterson, Theorem II.1.3. -/
theorem kpEisensteinHolomorphyKFiniteStatement_holds :
    KPEisensteinHolomorphyKFiniteStatement.{u} :=
  kpEisensteinHolomorphyKFiniteFromInputs.{u}
    kpNormalizedConstantTermHolomorphyKFinite.{u}
    kpEisensteinConstantTermPrincipleKFinite.{u, u}

end Langlands.KazhdanPatterson
