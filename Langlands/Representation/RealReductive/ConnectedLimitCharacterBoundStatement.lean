import Langlands.Representation.RealReductive.LimitOfDiscreteSeries

/-! # The uniform character bound for connected limits of discrete series -/

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive

universe u v w

/-- The bounded numerator conclusion in the proof of Knapp, Theorem 12.26(a),
printed p. 462, expressed on the full regular set using the absolute Weyl
discriminant. The Hilbert realization need not be unitary. -/
def ConnectedLimitCharacterBoundStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ]
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔥 →ₗ[ℝ] ℂ) (Δ : Set (𝔥 →ₗ[ℝ] ℂ))
    (δ : HilbertRepresentation.{v, w} G),
    R.IsLimitOfDiscreteSeries 𝔥 lam Δ δ → δ.IsIrreducible →
      ∃ (Θ : R.zeroGroup → ℂ) (C : ℝ), IsRegularCharacterFunction δ 1 μ Θ ∧ 0 ≤ C ∧
        ∀ x : R.zeroGroup, R.IsRegular (x : G) →
          Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ C

end Langlands.RealReductive

