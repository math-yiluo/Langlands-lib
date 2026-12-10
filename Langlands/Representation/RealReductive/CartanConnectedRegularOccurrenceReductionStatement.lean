import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open Classical in
/-- The parametrization, the signed numerator and exponential generation imply the regular
branch of compact Cartan occurrence for connected `⁰G`. -/
def CartanConnectedRegularOccurrenceReductionStatement (R : RealReductiveGroup A G) : Prop :=
  DiscreteSeriesParametrizationStatement.{u, v, w} R →
  DiscreteSeriesCartanParameterNumeratorStatement.{u, v, w} R →
  EllipticCartanSubgroupExpStatement R →
  R.IsConnectedRealPoints →
  ConnectedSpace R.zeroGroup →
  ∀ (h : LieSubalgebra ℝ R.lieAlgebra), R.IsEllipticCartan h →
  ∀ (P : Finset (h →ₗ[ℝ] ℂ)), R.IsCartanPositiveSystem h P →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (η : R.rhoCover h P →* ℂˣ), R.IsGenuineRhoCoverCharacter h P η →
    (¬ ∃ (n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup))
        (Q : Finset (h →ₗ[ℝ] ℂ)), R.IsConjugatePositiveSystem h (n : R.zeroGroup) P Q ∧
      R.imaginarySignature h P Q = -1 ∧
      ∀ x, (η x : ℂ) =
        R.rhoCoverWeylTranslate h (n : R.zeroGroup) P Q (fun y => (η y : ℂ)) x) →
  ∀ (lam : h →ₗ[ℝ] ℂ), R.IsRhoCoverDifferential h P η lam →
    R.IsRegularParameter h lam →
    ∃ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
      (Θ : R.zeroGroup → ℂ),
      R.IsDiscreteSeriesModuloSplit μ χ δ ∧ IsRegularCharacterFunction (R := R) δ χ μ Θ ∧
      ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient h P Θ η c

end Langlands.RealReductive
