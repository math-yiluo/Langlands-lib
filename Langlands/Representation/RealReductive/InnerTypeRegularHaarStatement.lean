import Langlands.Representation.RealReductive.Regular
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The nonvanishing locus of the Weyl discriminant of a group of inner type
has full Haar measure both on the group and on its norm-one subgroup. -/
def InnerTypeRegularHaarStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType →
    (∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G), μ.IsHaarMeasure →
      ∀ᵐ g ∂μ, R.IsRegular g) ∧
    (∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup),
      μ.IsHaarMeasure → ∀ᵐ g : R.zeroGroup ∂μ, R.IsRegular (g : G))

end Langlands.RealReductive
