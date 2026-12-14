import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentOfKFinite

namespace Langlands.KazhdanPatterson

universe u

/-- The finite-place consequence of Kazhdan–Patterson, Theorem II.2.1.
The smooth residue span is isotypic of type `V₀(ωᵥ)` at every finite place. -/
theorem kpThetaFiniteComponent : KPThetaFiniteComponentStatement.{u} :=
  kpThetaFiniteComponent_of_kFinite.{u} kpThetaFiniteComponentKFinite

end Langlands.KazhdanPatterson
