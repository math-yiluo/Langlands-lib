import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.IntegratedOperator

/-!
# Basic representations with imaginary noncentral exponent

The real part of a central exponent gives a positive scalar twist.
The finite orthogonal tempered decomposition and its summands serve for
both ordinary and covariant traces.
-/

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped BigOperators Manifold ContDiff InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A basic representation with imaginary exponent orthogonal to the split centre
is a positive twist of a unitary basic representation. Its finite orthogonal
tempered decomposition preserves the full central character and gives both trace
identities. -/
def BasicImaginaryTemperedStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual), P.IsBasicData δ ν →
    (∀ H : P.splitPart,
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → (ν H).re = 0) →
    let π := P.normalizedInduction δ ν
    (∃ (η : P.ComplexDual) (c : G →* ℝˣ),
      let π₀ := P.normalizedInduction δ η
      P.IsBasicData δ η ∧ (∀ H, η H = Complex.ofReal (ν H).im * Complex.I) ∧ π₀.IsUnitary ∧
      Continuous c ∧ (∀ g, 0 < (c g : ℝ)) ∧ (∀ g : R.zeroGroup, c g.val = 1) ∧
      ∃ e : π.Space ≃ₗᵢ[ℂ] π₀.Space, ∀ (g : G) (x : π.Space),
        e (π.action g x) = Complex.ofReal (c g : ℝ) • π₀.action g (e x)) ∧
    IsUnitaryOnZeroGroup R π ∧
    ∃ (ωZ : Subgroup.center G →* ℂˣ) (n : ℕ) (σ : Fin n → HilbertRepresentation.{v, max v w} G)
      (e : ∀ i, (σ i).Space →ₗᵢ[ℂ] π.Space),
      let HasTraceSumOn := fun (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
          (μ : Measure H) (f : G → ℂ) =>
        ∃ ti : Fin n → ℂ, (∀ i, HasTraceOn (σ i).action H μ f (ti i)) ∧
          HasTraceOn π.action H μ f (∑ i, ti i)
      HasCentralCharacter R (linearRepresentation π.action) ωZ ∧
      (∀ i, (σ i).IsIrreducible ∧
        (∃ μ : Measure R.zeroGroup, μ.IsHaarMeasure ∧ IsTempered R (σ i) μ) ∧
        HasCentralCharacter R (linearRepresentation (σ i).action) ωZ ∧
        ∀ (g : G) (x : (σ i).Space), e i ((σ i).action g x) = π.action g (e i x)) ∧
      (∀ i j, i ≠ j → ∀ (x : (σ i).Space) (y : (σ j).Space), ⟪e i x, e j y⟫_ℂ = 0) ∧
      (⨆ i, LinearMap.range (e i).toLinearMap) = ⊤ ∧
      (∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
        ∀ (f : G → ℂ), (letI := moduleNormedRing 𝔸
          letI := moduleNormedAlgebra 𝔸
          letI := R.expChartedSpace
          ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) → HasCompactSupport f →
        HasTraceSumOn (⊤ : Subgroup G) μ f) ∧
      (∀ (χ : R.splitComponent →* ℂˣ) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
        ∀ f : TestFunction R χ, HasTraceSumOn R.zeroGroup μ f)

end Langlands.RealReductive
