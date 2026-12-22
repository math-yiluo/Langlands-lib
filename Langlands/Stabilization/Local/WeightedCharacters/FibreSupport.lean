import Langlands.Stabilization.Local.WeightedCharacters.LeviTriangle
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Support on the fibres of the height projection -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open LeviTriangle MeasureTheory Topology

universe u v r

/-- The projection to the `l`-height on the affine fibre through `X` of
projection to the `m`-height, in the relative space model `V i = 𝒜_R^i`. -/
def fibreHeight {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Type v} (V : Λ → Submodule ℝ E) (m l : Λ)
    (X : E) (z : V m) : E := (V l)ᗮ.starProjection (X + z)

/-- Mœglin–Waldspurger X.4.2, p. 1184. A contributing Levi gives a closed
embedding on the fibre. Compactness over a single ambient height suffices. -/
def FibreSupportStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} [SemilatticeSup Λ] (V : Λ → Submodule ℝ E) (g m l : Λ) (X : E),
    (∀ i j, V (i ⊔ j) = V i ⊔ V j) → d V g m l ≠ 0 →
    IsClosedEmbedding (fibreHeight V m l X) ∧
    (∀ z, (V g)ᗮ.starProjection (fibreHeight V m l X z) = (V g)ᗮ.starProjection X) ∧
    ∀ {Y : Type r} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (ι : Y → V m), IsClosedEmbedding ι → ∀ (S : Set E) (f : Y → ℂ),
      IsCompact (S ∩ (V g)ᗮ.starProjection ⁻¹' {(V g)ᗮ.starProjection X}) →
      (∀ y, f y ≠ 0 → fibreHeight V m l X (ι y) ∈ S) →
      HasCompactSupport f ∧
      (∀ (μ : Measure Y) [IsLocallyFiniteMeasure μ], Continuous f → Integrable f μ) ∧
      (DiscreteTopology Y → Integrable f Measure.count ∧ ∃ s : Finset Y,
        (↑s : Set Y) = Function.support f ∧ (∫ y, f y ∂Measure.count) = ∑ y ∈ s, f y)

end Langlands.Stabilization.Local.WeightedCharacters
