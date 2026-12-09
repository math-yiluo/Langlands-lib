import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement

/-!
# The normalized intertwining coefficients from the normalized intertwining operators

This module states that the factorization of the continued Kazhdan–Patterson intertwining
integrals by completed root L-function ratios (`KPNormalizedIntertwiningCoefficientStatement`,
module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientStatement`) follows
from the existence of a family of normalized intertwining operators
(`KPNormalizedIntertwiningExistenceStatement`, module
`Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement`).

The file states this implication and does not prove it. See the paired Markdown.
-/

namespace Langlands.KazhdanPatterson

universe u

/-- The factorization of every continuation of the Kazhdan–Patterson intertwining integrals by
the completed root L-function ratios, with a normalized coefficient holomorphic on the strip
`n⟨λ + Re ν, β⟩ > -1` (`KPNormalizedIntertwiningCoefficientStatement`), follows from the existence
of a family of normalized intertwining operators for the Kazhdan–Patterson cover
(`KPNormalizedIntertwiningExistenceStatement`), at the same universe `u` of number fields. -/
def KPNormalizedIntertwiningCoefficientReduction : Prop :=
  KPNormalizedIntertwiningExistenceStatement.{u} → KPNormalizedIntertwiningCoefficientStatement.{u}

end Langlands.KazhdanPatterson
