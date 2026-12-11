import Langlands.Representation.RealReductive.Tempered

/-! # The discrete-series test using Hilbert-space coefficients -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- When the norm-one subgroup is the whole group, an irreducible Hilbert action
satisfies the discrete-series test precisely when it is unitary and all its
Hilbert-space coefficients are square integrable. -/
def DiscreteSeriesHilbertCoefficientsStatement : Prop :=
  have := ‹BorelSpace R.zeroGroup›;
  R.zeroGroup = ⊤ →
  ∀ (μ : Measure G), μ.IsHaarMeasure →
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible →
      (IsDiscreteSeries R π (μ.comap (Subtype.val : R.zeroGroup → G)) ↔
        π.IsUnitary ∧ ∀ x y, MemLp (fun g : G => ⟪x, π.action g y⟫_ℂ) 2 μ)

end Langlands.RealReductive
