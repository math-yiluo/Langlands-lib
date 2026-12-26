import Langlands.Stabilization.Geometric.HeckeCoefficientComparison
import Langlands.Stabilization.Geometric.CentralCharacterConventionProof
import Langlands.Stabilization.Geometric.RegularOrbitTranslationProof
import Langlands.Stabilization.Geometric.UnipotentCoefficientExtractionProof

/-! Coefficient comparison for Hecke tests when the place set contains a finite place. -/

universe u v w r

namespace Langlands.Stabilization.Geometric

theorem heckeCoefficientComparison : HeckeCoefficientComparisonStatement.{u,v,w,r} :=
  heckeCoefficientComparison_of centralCharacterConvention regularOrbitTranslation
    unipotentCoefficientExtraction

end Langlands.Stabilization.Geometric
