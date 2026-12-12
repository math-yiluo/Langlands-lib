import Langlands.Covering.KazhdanPatterson.KPCoverTorusIntertwiningSingularitiesReduction
import Langlands.Covering.KazhdanPatterson.KPStarSelectedEntireContinuationProof

set_option autoImplicit false

universe u

namespace Langlands.KazhdanPatterson

/-- The torus intertwining operators have a common singular set independent of finite level. -/
theorem kpCoverTorusIntertwiningSingularities :
    KPCoverTorusIntertwiningSingularitiesStatement.{u} := by
  apply kpCoverTorusIntertwiningSingularitiesReduction
  intro K _ _ n _ hζ m c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μA hμA hε
  exact WeilHilbertSymbol.kpStarSelectedEntireContinuation.{u}
    hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA hμA hε

end Langlands.KazhdanPatterson
