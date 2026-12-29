import Langlands.Endoscopy.Archimedean.EllipticRealization
import Langlands.Endoscopy.Archimedean.PrimarySpectralCharacter

/-! # The ordinary block of an elliptic realization -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w

/-- An elliptic realization is nonzero, unitary on the ordinary group and
admissible of finite length. Its Harish-Chandra module and all the ordinary
constituents have one infinitesimal character. -/
def EllipticInductionBlockStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}, R.IsInnerType →
    ∀ {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {P₀ : ParabolicPair R}
      {θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra} {p : NormalizerLift.{u,v,w} B ω}
      (M : EllipticRealization P₀ θ p),
      let π := M.T.extend
      Nontrivial π.ordinary.Space ∧ π.ordinary.IsUnitary ∧ π.AdmissibleFinite R ∧
      ∃! χ, HasInfinitesimalCharacterOnHarishChandraModule R π.ordinary.toFrechet χ ∧
        CommonInfinitesimalCharacter R π.ordinary χ

end Langlands.Endoscopy.Archimedean
