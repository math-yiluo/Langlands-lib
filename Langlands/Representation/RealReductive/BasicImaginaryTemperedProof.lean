import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitIrreducibleProof
import Langlands.Representation.RealReductive.ConnectedIrreducibleLimitCoefficientsProof
import Langlands.Representation.RealReductive.ConnectedBifiniteDiscreteSeriesInductionProof
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionProof
import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedRealizationReductionProof
import Langlands.Representation.RealReductive.NondegenerateLimitTemperedReductionProof
import Langlands.Representation.RealReductive.BasicImaginaryTemperedReductionProof
import Langlands.Representation.RealReductive.InductionBasicProof
import Langlands.Representation.RealReductive.TemperedInductionDecompositionProof

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

theorem basicImaginaryTempered
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    BasicImaginaryTemperedStatement.{u,v,w} R := by
  have hReal := connectedLimitInductionReduction.{u,v,w} connectedNondegenerateLimitIrreducible
    connectedIrreducibleLimitCoefficients connectedBifiniteDiscreteSeriesInduction
  have hTemp := connectedNondegenerateLimitTemperedRealizationReduction hReal
  exact basicImaginaryTemperedReduction inductionBasicStatement temperedInductionDecomposition
    (nondegenerateLimitTemperedReduction hTemp) A G R

end Langlands.RealReductive
