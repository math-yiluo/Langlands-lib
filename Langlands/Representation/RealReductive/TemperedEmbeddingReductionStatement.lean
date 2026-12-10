import Langlands.Representation.RealReductive.DiscreteSeriesInductionFineConstituentsStatement
import Langlands.Representation.RealReductive.TemperedDiscreteSeriesEmbeddingStatement
import Langlands.Representation.RealReductive.UnitaryTemperedEmbeddingStatement

/-! # Reductions for tempered embedding -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The unitary presentation follows from discrete-series embedding and the
fine constituent assertion. The full tempered presentation follows from the
unitary presentation by a twist along the split centre. -/
def TemperedEmbeddingReductionStatement : Prop :=
  (TemperedDiscreteSeriesEmbeddingStatement.{u, v, w} →
    DiscreteSeriesInductionFineConstituentsStatement.{u, v, w} →
    UnitaryTemperedEmbeddingStatement.{u, v, w}) ∧
  (UnitaryTemperedEmbeddingStatement.{u, v, w} → TemperedEmbeddingStatement.{u, v, w})

end Langlands.RealReductive
