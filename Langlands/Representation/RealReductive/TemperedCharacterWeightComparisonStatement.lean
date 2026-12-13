import Langlands.Representation.RealReductive.TemperedCharacterBasicInequalityStatement
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement
import Langlands.Representation.RealReductive.WeylDiscriminantWeightIntegrableStatement
import Langlands.Representation.RealReductive.ZeroReductive

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The weighted integral of the reciprocal Weyl denominator and the basic
inequality on the norm-one group imply weighted character integrability. -/
def TemperedCharacterWeightComparisonStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  WeylDiscriminantWeightIntegrableStatement R →
  (∀ (hI : R.IsInnerType) [MeasurableSpace (R.zeroReductive hI).zeroGroup]
    [BorelSpace (R.zeroReductive hI).zeroGroup],
    TemperedCharacterBasicInequalityStatement.{u, v, w} (R.zeroReductive hI)) →
  TemperedCharacterWeightIntegrableStatement.{u, v, w} R

end Langlands.RealReductive
