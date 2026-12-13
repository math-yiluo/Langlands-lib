import Langlands.Representation.RealReductive.BlattnerModel

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

open MeasureTheory

/-- The Blattner spectrum determines the character on the regular compact Cartan. -/
def BlattnerCartanTraceStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsHarishChandraParameter 𝔱 lam → R.IsRegularParameter 𝔱 lam →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary →
  ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
    IsHarishChandraModuleOf R π.toFrechet ρ d → R.HasBlattnerSpectrum 𝔱 lam d →
  ∀ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) π 1 μ Θ →
    R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ

end Langlands.RealReductive
