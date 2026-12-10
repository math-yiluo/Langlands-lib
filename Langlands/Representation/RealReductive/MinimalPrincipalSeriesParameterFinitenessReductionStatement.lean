import Langlands.Representation.RealReductive.CompactInfinitesimalCharacterFinitenessStatement
import Langlands.Representation.RealReductive.LanglandsDecompositionStatement
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesParameterFinitenessStatement

/-! # Reduction of the minimal principal-series parameter count -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The Langlands decomposition, the character formula for normalized induction,
and compact-group character finiteness imply the minimal principal-series
parameter count in inner type. -/
def MinimalPrincipalSeriesParameterFinitenessReductionStatement : Prop :=
  LanglandsDecompositionStatement.{u, v} →
    InducedInfinitesimalCharacterStatement.{u, v, w} →
    CompactInfinitesimalCharacterFinitenessStatement.{u, v, w} →
    MinimalPrincipalSeriesParameterFinitenessStatement.{u, v, w}

end Langlands.RealReductive
