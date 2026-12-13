import Langlands.Representation.RealReductive.BlattnerModel
import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness
import Langlands.Representation.RealReductive.JacquetModule
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w s

/-- A minimal quotient exponent at regular infinitesimal character gives a weight
of the Jacquet module in every dominant integral upward translation. -/
def JacquetWeightTranslationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [ConnectedSpace G] (hI : R.IsInnerType)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (h𝔱 : R.IsCompactCartan 𝔱)
    (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsRegularParameter 𝔱 lam → R.IsAnalyticallyIntegral 𝔱 lam →
    ∀ hΔ : R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam),
    ∀ X : GKModule.{u, v, w} R, X.IsAdmissible → X.IsFinitelyGenerated →
    (∀ z : R.envelopingCenter, Langlands.Archimedean.envelopingAction X.lieAction z =
        algebraMap ℂ (Module.End ℂ X.Space) (R.compactCartanCentralCharacter h𝔱 hΔ lam z)) →
    ∀ (P : ParabolicPair R), P.IsMinimal → FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1) →
    ∀ (f : X.Space →ₗ[ℂ] ℂ), f ≠ 0 → X.nilradicalPower P 1 ≤ f.ker →
    ∀ η : P.splitPart →ₗ[ℝ] ℂ,
      (∀ (H : P.splitPart) (x : X.Space),
        f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
          η H * f x) →
    ∀ H ∈ P.closedPositiveChamber, H ≠ 0 →
      ∃ T : 𝔱, (∃ α : 𝔱 →ₗ[ℝ] ℂ, R.IsRoot 𝔱 α ∧ (α T).im < 0) ∧
        (η H).re = P.rho H + (lam T).im ∧
        ∀ μ : 𝔱 →ₗ[ℝ] ℂ, R.IsDominant 𝔱 (R.positiveRootsOfForm 𝔱 lam) μ →
        R.IsAnalyticallyIntegral 𝔱 μ →
        ∀ F : GKModule.{u, v, s} R, FiniteDimensional ℂ F.Space → F.IsIrreducible →
          R.compactCartanHighestWeightSpace (R.positiveRootsOfForm 𝔱 lam) F.lieAction μ ≠ ⊥ →
          let Y := X.translation F (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)) hI
          ∃ g ∈ Y.jacquetModule P, g ≠ 0 ∧ ∃ c : ℂ,
            c.re = P.rho H + ((lam + μ) T).im ∧
            ∀ x : Y.Space,
              g (Y.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
                c * g x

end Langlands.RealReductive
