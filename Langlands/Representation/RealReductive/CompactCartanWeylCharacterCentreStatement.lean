import Langlands.Representation.RealReductive.CompactCartanExponentialStatement
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-! # Shifted compact Cartan characters on the centre -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every shifted Weyl character in the compact Cartan formula has the same value as
the identity character at each central element of the compact Cartan subgroup. -/
def CompactCartanWeylCharacterCentreStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  CompactCartanExponentialStatement R →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
    ∀ (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsRegularParameter 𝔱 lam →
      let B := R.compactCartanSubgroup 𝔱
      let ρ := RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)
      ∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne G) B)
        (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱)
        (χ ξ : B →* ℂˣ),
        R.IsCharacterDifferential 𝔱 χ (lam - ρ) →
        R.IsCharacterDifferential 𝔱 ξ (R.weylAct 𝔱 n hn lam - ρ) →
        ∀ b : B, (b : G) ∈ Subgroup.center G → ξ b = χ b

end Langlands.RealReductive
