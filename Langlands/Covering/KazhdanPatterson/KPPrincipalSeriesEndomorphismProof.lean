import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesEndomorphismReduction
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeylTranslate

namespace Langlands.KazhdanPatterson

universe u

/-- Under the root condition, a genuine principal series of the Kazhdan–Patterson cover has a
one-dimensional space of endomorphisms. -/
theorem kpPrincipalSeriesEndomorphism : KPPrincipalSeriesEndomorphismStatement.{u} :=
  kpPrincipalSeriesEndomorphism_of_weylTranslate kpPrincipalSeriesWeylTranslate

end Langlands.KazhdanPatterson
