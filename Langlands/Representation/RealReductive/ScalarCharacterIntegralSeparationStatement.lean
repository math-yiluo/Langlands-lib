import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.IntegratedOperator

/-! # Reduction of finite-dimensional integrated actions to scalar characters -/

namespace Langlands.RealReductive

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Suppose the compact adjoint action fixes the enveloping centre. If the integrated action
of a continuous compactly supported function vanishes in every finite-dimensional representation
with a scalar infinitesimal character, then it vanishes in every finite-dimensional Hilbert
representation in which adjoints of group operators are again group operators via `adj`. -/
def ScalarCharacterIntegralSeparationStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  (∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint (k : G) z = z) →
  ∀ (adj : G → G) (μ : Measure (⊤ : Subgroup G)), IsFiniteMeasureOnCompacts μ →
  ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
    (∀ (V : HilbertRepresentation.{v, w} G), FiniteDimensional ℂ V.Space →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R V.toFrechet) χ →
        ∀ x : V.Space, (∫ g : (⊤ : Subgroup G), f g • V.action g x ∂μ) = 0) →
  ∀ (V : HilbertRepresentation.{v, w} G), FiniteDimensional ℂ V.Space →
    (∀ (g : G) (x y : V.Space), ⟪V.action (adj g) x, y⟫_ℂ = ⟪x, V.action g y⟫_ℂ) →
    ∀ x : V.Space, (∫ g : (⊤ : Subgroup G), f g • V.action g x ∂μ) = 0

end Langlands.RealReductive
