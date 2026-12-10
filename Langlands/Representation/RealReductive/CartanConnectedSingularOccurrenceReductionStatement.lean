import Langlands.Representation.Archimedean.HarishChandraRegularCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionStatement
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionStatement
import Langlands.Representation.RealReductive.NondegenerateLimitExistenceStatement

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open Classical in
/-- The singular occurrence reduction for a connected `⁰G` in split rank at most one. -/
def CartanConnectedSingularOccurrenceReductionStatement (R : RealReductiveGroup A G) : Prop :=
  Langlands.Archimedean.HarishChandraRegularCharacterStatement.{u, u, v, w} →
  LimitOfDiscreteSeriesCartanNumeratorRankOneStatement.{u, v, w} R →
  EllipticCartanSubgroupExpStatement R → R.HasSplitRankAtMostOne →
  ∀ hR : R.IsConnectedRealPoints,
  let hI := connectedRealPointsInnerType A G R hR
  NondegenerateLimitExistenceRankOneStatement.{u, v, w} (R.zeroReductive hI).identityComponent →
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
    (¬ R.IsRegularParameter h lam) →
    ∃ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
      (Θ : R.zeroGroup → ℂ),
      R.IsNondegenerateLimitModuloSplit hI χ δ ∧ IsRegularCharacterFunction (R := R) δ χ μ Θ ∧
      ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient h P Θ η c

end Langlands.RealReductive
