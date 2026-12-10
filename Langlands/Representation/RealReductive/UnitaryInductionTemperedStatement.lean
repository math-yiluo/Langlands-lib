import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.Tempered

/-! # Unitary parabolic induction preserves temperedness -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

/-- For a linear real reductive group of inner type, normalized induction from
a unitary tempered representation of `M` with imaginary exponent is
tempered. Temperedness uses coefficients on the zero groups with their Haar
measures. Knapp 1986, §VII.11, printed p. 198, property (2), treats
irreducible inducing data. Weak containment under induction gives the
general statement. -/
def UnitaryInductionTemperedStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μM : Measure P.zeroLevi.zeroGroup) [Measure.IsHaarMeasure μM]
    (μG : Measure R.zeroGroup) [Measure.IsHaarMeasure μG]
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    R.IsInnerType → σ.IsUnitary → IsTempered P.zeroLevi σ μM →
    (∀ H : P.splitPart, (ν H).re = 0) →
    IsTempered R (P.normalizedInduction σ ν) μG

end Langlands.RealReductive
