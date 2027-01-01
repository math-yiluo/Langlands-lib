import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationReduction
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationIdentity
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationStages
import Langlands.Stabilization.Local.WeightedPadic.FiniteChartsProof
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationTempered
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveFinitenessProof

/-! # Generation by tempered inducing data with finite support at each level -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u

/-- Generate point traces and whole induction families from the same collection. -/
theorem inductionGeneration : InductionGenerationStatement.{u} :=
  Generation.reduction Generation.primitiveFiniteness Generation.finiteCharts Generation.inStages
    Generation.temperedInduction Generation.identityInduction Generation.irreducibleSpan

end Langlands.Stabilization.Local.WeightedPadic
