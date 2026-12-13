import Langlands.Representation.RealReductive.CuspidalCartanMoment

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

open MeasureTheory

/-- A cusp form nonzero at one detects a compact Cartan and, in the connected case, a regular mode. -/
def CuspidalRegularMomentStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → ∀ h : R.zeroGroup = ⊤,
  ∀ f : G → ℂ, R.IsFullGroupCuspForm f → f 1 ≠ 0 →
    (∃ 𝔱 : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan 𝔱) ∧
    (ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ [MeasurableSpace (R.compactCartanSubgroup 𝔱)] [BorelSpace (R.compactCartanSubgroup 𝔱)]
    (τ : Measure (R.compactCartanSubgroup 𝔱)), τ.IsHaarMeasure → IsProbabilityMeasure τ →
      ∃ (lam : 𝔱 →ₗ[ℝ] ℂ) (Θ : R.zeroGroup → ℂ),
        R.IsHarishChandraParameter 𝔱 lam ∧ R.IsRegularParameter 𝔱 lam ∧
        R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ ∧ R.cartanMoment h 𝔱 μ τ f Θ ≠ 0)

end Langlands.RealReductive
