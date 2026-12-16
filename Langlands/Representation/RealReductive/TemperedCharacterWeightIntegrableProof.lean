import Langlands.Representation.RealReductive.TemperedCharacterWeightComparisonProof
import Langlands.Representation.RealReductive.WeylDiscriminantWeightIntegrableProof
import Langlands.Representation.RealReductive.TemperedCharacterBasicInequalityProof

/-! # Integrability of a tempered character against the Harish-Chandra weight -/

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

/-- The weighted integrability estimate on the norm-one group, combining the
basic inequality with the weighted integral of the reciprocal Weyl denominator. -/
theorem temperedCharacterWeightIntegrable
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    TemperedCharacterWeightIntegrableStatement.{u,v,w} R := by
  refine temperedCharacterWeightComparison (R := R) ?_ ?_
  · exact weylDiscriminantWeightIntegrable R
  · intro hI _ _
    exact temperedCharacterBasicInequality.{u,v,w} (R.zeroReductive hI)

end Langlands.RealReductive.RealReductiveGroup
