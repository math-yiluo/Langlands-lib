import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityReduction
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesQuotientJacquetProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeylTranslate
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesEndomorphismReduction

/-! # The root-character irreducibility criterion for genuine principal series

Kazhdan–Patterson, *Metaplectic forms* (1984), Corollary I.2.8: for the parameter-`c` cover of
`GL_r(F)`, the genuine principal series is irreducible when no positive-root character equals
the absolute value character or its inverse. The theorem combines the reduction
`kpPrincipalSeriesIrreducibility_of_inputs` with proofs of its three inputs. -/

namespace Langlands.KazhdanPatterson

universe u

/-- **Kazhdan–Patterson, Corollary I.2.8.** For the parameter-`c` cover of `GL_r(F)`, the
genuine principal series of a continuous genuine character is irreducible when every
positive-root character differs from the absolute value character and from its inverse. -/
theorem kpPrincipalSeriesIrreducibility : KPPrincipalSeriesIrreducibilityStatement.{u} :=
  kpPrincipalSeriesIrreducibility_of_inputs kpPrincipalSeriesWeylTranslate
    (kpPrincipalSeriesEndomorphism_of_weylTranslate kpPrincipalSeriesWeylTranslate)
    kpPrincipalSeriesQuotientJacquet

end Langlands.KazhdanPatterson
