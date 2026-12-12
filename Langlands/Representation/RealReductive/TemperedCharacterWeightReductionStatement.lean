import Langlands.Representation.RealReductive.TemperedCharacterBasicInequalityStatement
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement
import Langlands.Representation.RealReductive.WeylDiscriminantCompactAverageStatement
import Langlands.Representation.RealReductive.ZeroReductive

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The compact average estimate together with the basic inequality on the norm-one
group implies character integrability. This is the weighted comparison suggested by
Harish-Chandra (1966), *Discrete series II*, Lemma 25, printed p. 35, and Wallach
(1988), Corollary 8.6.3, printed p. 322. -/
def TemperedCharacterWeightReductionStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  WeylDiscriminantCompactAverageStatement R →
  (∀ (hI : R.IsInnerType) [MeasurableSpace (R.zeroReductive hI).zeroGroup]
    [BorelSpace (R.zeroReductive hI).zeroGroup],
    TemperedCharacterBasicInequalityStatement.{u, v, w} (R.zeroReductive hI)) →
  TemperedCharacterWeightIntegrableStatement.{u, v, w} R

end Langlands.RealReductive
