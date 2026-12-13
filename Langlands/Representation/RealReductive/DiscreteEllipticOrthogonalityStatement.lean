import Langlands.Representation.RealReductive.CuspidalCartanMoment

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

open MeasureTheory
open scoped InnerProductSpace

/-- The elliptic moment of an inverse diagonal coefficient detects equivalence. -/
def DiscreteEllipticOrthogonalityStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G → ∀ h : R.zeroGroup = ⊤,
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ [MeasurableSpace (R.compactCartanSubgroup 𝔱)] [BorelSpace (R.compactCartanSubgroup 𝔱)]
    (τ : Measure (R.compactCartanSubgroup 𝔱)), τ.IsHaarMeasure → IsProbabilityMeasure τ →
  ∀ π σ : HilbertRepresentation.{v, w} G,
    π.IsIrreducible → IsDiscreteSeries R π μ → σ.IsIrreducible → IsDiscreteSeries R σ μ →
  ∀ x ∈ Langlands.Archimedean.kFiniteVectors
    (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact, x ≠ 0 →
  ∀ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) σ 1 μ Θ →
    (R.cartanMoment h 𝔱 μ τ (fun g => ⟪x, π.action g⁻¹ x⟫_ℂ) Θ ≠ 0 ↔ π.IsEquivalent σ)

end Langlands.RealReductive
