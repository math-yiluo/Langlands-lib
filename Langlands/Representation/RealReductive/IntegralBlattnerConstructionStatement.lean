import Langlands.Representation.RealReductive.BlattnerModel

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Construction with integral half sum, uniformly over connected linear groups. -/
def IntegralBlattnerConstructionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsHarishChandraParameter 𝔱 lam → R.IsRegularParameter 𝔱 lam →
    R.IsAnalyticallyIntegral 𝔱 (RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)) →
    ∃ X : GKModule.{u, v, w} R, R.IsBlattnerModel 𝔱 lam X

end Langlands.RealReductive
