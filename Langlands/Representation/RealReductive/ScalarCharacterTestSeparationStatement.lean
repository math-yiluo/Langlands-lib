import Langlands.Representation.RealReductive.ScalarCharacterIntegralSeparationStatement
import Langlands.Representation.RealReductive.StarMatrixCoefficientSeparationStatement

/-! # Separation of test functions by scalar infinitesimal characters -/

namespace Langlands.RealReductive

open MeasureTheory

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Suppose the compact adjoint action fixes the enveloping centre and `G` has a continuous
faithful matrix representation carrying `adj` to conjugate transpose. Continuous compactly
supported functions are determined by their integrated actions on finite-dimensional
representations with scalar infinitesimal character. -/
def ScalarCharacterTestSeparationStatement (R : RealReductiveGroup 𝔸 G)
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (⊤ : Subgroup G)]
    [BorelSpace (⊤ : Subgroup G)] : Prop :=
  (∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint (k : G) z = z) →
  ∀ adj : G → G,
    (∃ (ι : Type w) (hFin : Fintype ι) (hEq : DecidableEq ι),
      letI := hFin
      letI := hEq
      ∃ ρ : G →* Matrix ι ι ℂ,
        Continuous ρ ∧ Function.Injective ρ ∧ ∀ g, ρ (adj g) = star (ρ g)) →
  ∀ μ : Measure (⊤ : Subgroup G), μ.IsHaarMeasure →
  ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
    (∀ (V : HilbertRepresentation.{v, w} G), FiniteDimensional ℂ V.Space →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R V.toFrechet) χ →
        ∀ x : V.Space, (∫ g : (⊤ : Subgroup G), f g • V.action g x ∂μ) = 0) → f = 0

end Langlands.RealReductive
