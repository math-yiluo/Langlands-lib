import Langlands.Representation.RealReductive.CompactInfinitesimalCharacterFinitenessProof
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterProof
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesParameterFinitenessReductionProof

/-! # Finiteness of minimal principal-series parameters -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- At a fixed infinitesimal character in inner type, a fixed minimal parabolic
has finitely many principal-series parameters up to inducing equivalence. -/
theorem minimalPrincipalSeriesParameterFiniteness :
    MinimalPrincipalSeriesParameterFinitenessStatement.{u, v, w} :=
  minimalPrincipalSeriesParameterFinitenessReduction.{u, v, w}
    langlandsDecomposition.{u, v}
    inducedInfinitesimalCharacter.{u, v, w}
    compactInfinitesimalCharacterFiniteness.{u, v, w}

end Langlands.RealReductive
