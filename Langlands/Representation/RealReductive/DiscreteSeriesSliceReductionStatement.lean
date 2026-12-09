import Langlands.Representation.RealReductive.DiscreteSeriesExistenceStatement
import Langlands.Representation.RealReductive.CompactCentreTempered

/-! # Reduction of discrete-series existence to the norm-one group -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- Given the coefficient transfer to the norm-one group, existence of an irreducible
discrete series modulo the split component is equivalent to existence of an irreducible
discrete series of the norm-one group, for compatible Haar measures. -/
def DiscreteSeriesSliceReductionStatement : Prop :=
  CompactCentreTemperedStatement.{u, v, w} →
  ∀ (hR : R.IsInnerType) [MeasurableSpace (R.zeroReductive hR).zeroGroup]
    [BorelSpace (R.zeroReductive hR).zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    ∃ μ₀ : Measure (R.zeroReductive hR).zeroGroup, μ₀.IsHaarMeasure ∧
      μ₀.map Subtype.val = μ ∧
      ((∃ π : HilbertRepresentation.{v, w} G,
          π.IsIrreducible ∧ IsDiscreteSeries R π μ ∧
          ∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧
            ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ) • x) ↔
        ∃ σ : HilbertRepresentation.{v, w} R.zeroGroup,
          σ.IsIrreducible ∧ IsDiscreteSeries (R.zeroReductive hR) σ μ₀)

end Langlands.RealReductive
