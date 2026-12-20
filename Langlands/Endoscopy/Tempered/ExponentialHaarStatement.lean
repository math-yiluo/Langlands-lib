import Langlands.Endoscopy.Tempered.ExponentialFactorStatement

/-! # Local comparison of Haar measures in exponential coordinates -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open NormedSpace MeasureTheory

universe f g y v

/-- A single positive rescaling of a two-sided Haar measure agrees with
additive Haar measure on all sufficiently small compact open sets in
exponential coordinates, including after an arbitrary inner conjugation. -/
def ExponentialHaarStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y]
    [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G) (L : AddSubgroup Y),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ x ∈ e.source, ρ (e x) = exp (i x)) →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    ∃ c : ℝ≥0, 0 < c ∧ ∃ V ∈ 𝓝 (0 : Y), V ⊆ e.source ∧
      ∀ U ⊆ V, IsOpen U → IsCompact U →
        (c • μ).real (e '' U) = ν.real U ∧
        ∀ a : G, (c • μ).real ((fun x => a * e x * a⁻¹) '' U) = ν.real U

end Langlands.Endoscopy.Tempered
