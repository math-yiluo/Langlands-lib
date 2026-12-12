import Langlands.Representation.RealReductive.CasimirMultiplier
import Langlands.Representation.RealReductive.ScalarCharacterTestSeparationStatement

/-! # Subtraction of regularizations by Casimir multipliers -/

namespace Langlands.RealReductive

open MeasureTheory

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The factorization of integrated actions through scalar Casimir transforms determines
subtraction of regularizations on a group with faithful adjoint-compatible matrices. -/
def CasimirMultiplierSubtractionStatement (R : RealReductiveGroup 𝔸 G)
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
  ∀ (Ω : R.envelopingCenter) (f : CasimirMultiplier → G → ℂ),
    (∀ α, Continuous (f α)) → (∀ α, HasCompactSupport (f α)) →
    (∀ (V : HilbertRepresentation.{v, w} G), FiniteDimensional ℂ V.Space →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R V.toFrechet) χ →
        ∀ x : V.Space, ∃ y : V.Space, ∀ α,
          (∫ g : (⊤ : Subgroup G), f α g • V.action g x ∂μ) = α.transform (χ Ω) • y) →
    ∀ α β : CasimirMultiplier, ∃ γ : CasimirMultiplier,
      γ.radius = max α.radius β.radius ∧ (∀ z, γ.transform z = α.transform z - β.transform z) ∧
        f γ = f α - f β

end Langlands.RealReductive
