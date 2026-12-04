import Langlands.Covering.KazhdanPatterson.CoverJordanHolderReduction
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof

namespace Langlands.KazhdanPatterson

universe u

/-- The normalized inductions of associated cuspidal data have matching composition factors. -/
theorem kpLeviCuspidalJordanHolder : KPLeviCuspidalJordanHolderStatement.{u} :=
  kpLeviCuspidalJordanHolder_of_inputs kpLeviParabolicGeometry kpLeviParabolicStages
    kpLeviCuspidalTheory kpLeviCuspidalGeometricLemma

end Langlands.KazhdanPatterson
