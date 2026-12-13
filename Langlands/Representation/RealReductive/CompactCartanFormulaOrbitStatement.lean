import Langlands.Representation.RealReductive.DiscreteSeriesParameter

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- The compact Cartan formula distinguishes precisely the compact Weyl orbits. -/
def CompactCartanFormulaOrbitStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsHarishChandraParameter 𝔱 lam → R.IsRegularParameter 𝔱 lam →
  ∀ (ν : 𝔱 →ₗ[ℝ] ℂ), R.IsHarishChandraParameter 𝔱 ν → R.IsRegularParameter 𝔱 ν →
  ∀ Θ Ψ : R.zeroGroup → ℂ,
    R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ → R.IsDiscreteSeriesCharacterFormula 𝔱 ν Ψ →
    ((∀ g : R.zeroGroup, (g : G) ∈ R.compactCartanSubgroup 𝔱 → R.IsRegular (g : G) →
      Θ g = Ψ g) ↔ R.IsWeylConjugate 𝔱 lam ν)

end Langlands.RealReductive
