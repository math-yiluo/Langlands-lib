import Langlands.Representation.RealReductive.BlattnerModel
import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- Fundamental series on a compact Cartan, including unitarity of upward translations
by analytically integral dominant weights in the same chamber. -/
def CompactCartanFundamentalSeriesStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [ConnectedSpace G] (hI : R.IsInnerType)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (h𝔱 : R.IsCompactCartan 𝔱)
    (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsRegularParameter 𝔱 lam →
    ∀ hΔ : R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam),
    let Δ := R.positiveRootsOfForm 𝔱 lam
    R.IsAnalyticallyIntegral 𝔱 (lam - RealReductiveGroup.rho Δ) →
    R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (R.compactCartanLowestKTypeWeight Δ lam) →
    ∃ X : GKModule.{u, v, max u v} R,
      X.IsIrreducible ∧ X.IsAdmissible ∧
      R.harishChandraPair.IsUnitarizable X.compactAction X.lieAction ∧
      R.HasBlattnerSpectrum 𝔱 lam X.lieAction ∧
      (∀ z : R.envelopingCenter, Langlands.Archimedean.envelopingAction X.lieAction z =
        algebraMap ℂ (Module.End ℂ X.Space) (R.compactCartanCentralCharacter h𝔱 hΔ lam z)) ∧
      ∀ μ : 𝔱 →ₗ[ℝ] ℂ, R.IsDominant 𝔱 Δ μ → R.IsAnalyticallyIntegral 𝔱 μ →
        ∃ F : GKModule.{u, v, max u v} R, FiniteDimensional ℂ F.Space ∧ F.IsIrreducible ∧
          R.compactCartanHighestWeightSpace Δ F.lieAction μ ≠ ⊥ ∧
          let Y := X.translation F (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)) hI
          Y.IsIrreducible ∧ Y.IsAdmissible ∧
            R.harishChandraPair.IsUnitarizable Y.compactAction Y.lieAction

end Langlands.RealReductive
