import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ProperCocycleSectionsReduction
import Langlands.AlgebraicGeometry.PointManifold.CompactImmersionZariskiClosed

/-! # Morphisms between analytified vector bundles on proper complex schemes are algebraic -/

namespace Langlands.Cohomology.ArtinComparison

/-- **Morphisms between analytified algebraic vector bundles are algebraic** (fullness of
analytification in proper GAGA, for finite locally free sheaves). On a smooth proper complex
scheme, every morphism between the analytifications of two finite locally free sheaves of
modules is the analytification of a morphism of sheaves of modules. -/
theorem properAnalyticLocallyFreeHomAlgebraization :
    ProperAnalyticLocallyFreeHomAlgebraizationStatement :=
  properAnalyticLocallyFreeHomAlgebraization_of_cocycleSections
    (properAlgebraicCocycleSections_of_compactImmersion
      Langlands.AlgebraicGeometry.PointManifold.compactImmersionZariskiClosed)

end Langlands.Cohomology.ArtinComparison
