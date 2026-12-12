import Langlands.Representation.RealReductive.CompactCartanIntegralCover
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- One connected cover giving integral half sums for all regular shifted parameters. -/
def CompactCartanIntegralCoverStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∃ (𝔹 : Type u) (_ : Ring 𝔹) (_ : Algebra ℝ 𝔹) (_ : FiniteDimensional ℝ 𝔹)
    (_ : TopologicalSpace 𝔹) (_ : IsModuleTopology ℝ 𝔹)
    (H : Type v) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (S : RealReductiveGroup 𝔹 H)
    (𝔰 : LieSubalgebra ℝ S.lieAlgebra) (p : H →* G) (e : 𝔰 ≃ₗ[ℝ] 𝔱),
    ConnectedSpace H ∧ S.IsCompactCartan 𝔰 ∧ IsCompactCartanCover R S 𝔱 𝔰 p e ∧
    ∀ (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsHarishChandraParameter 𝔱 lam → R.IsRegularParameter 𝔱 lam →
      let ν := lam ∘ₗ e.toLinearMap
      S.IsHarishChandraParameter 𝔰 ν ∧ S.IsRegularParameter 𝔰 ν ∧
      S.IsAnalyticallyIntegral 𝔰 (RealReductiveGroup.rho (S.positiveRootsOfForm 𝔰 ν))

end Langlands.RealReductive
