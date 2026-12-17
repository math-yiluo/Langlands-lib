import Langlands.Representation.Archimedean.GardingKernelOperations
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors

/-! # Anti-genuine square tests at infinity -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Archimedean
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Autocorrelation with respect to left Haar measure, expressed as
convolution with respect to the inverse measure. -/
def kpManifoldCorrelation (s : ManifoldTestFunction 𝓘(ℝ, E) G) : ManifoldTestFunction 𝓘(ℝ, E) G :=
  let f : smoothCompactKernels E G := ⟨s.val, s.property⟩
  let h := gardingKernelConvolution μ.inv (adjointGardingKernel f) f
  ⟨h.val, h.property⟩

/-- Project the autocorrelation to the inverse character under left translation
of the argument by the coefficient group. -/
def kpArchTestSquare {A : Type} [Group A] [Fintype A] (j : A →* G) (ε : A →* ℂˣ)
    (s : ManifoldTestFunction 𝓘(ℝ, E) G) : ManifoldTestFunction 𝓘(ℝ, E) G :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (ε a : ℂ) •
    leftTranslateManifoldTest 𝓘(ℝ, E) (j a)⁻¹ (kpManifoldCorrelation μ s)

/-- A common anti-genuine kernel for the square on every genuine continuous
unitary action, with a pointwise formula for use in orbital integrals. -/
def KPArchTestSquareStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {A : Type} [Group A] [Fintype A] (j : A →* G) (ε : A →* ℂˣ)
    (s : ManifoldTestFunction 𝓘(ℝ, E) G),
    let k := kpArchTestSquare μ j ε s
    (∀ x, k.val x = (Fintype.card A : ℂ)⁻¹ * ∑ a : A, (ε a : ℂ) *
      ∫ y, star (s.val y) * s.val (y * (j a * x)) ∂μ) ∧
    (∀ a x, k.val (j a * x) = (ε a : ℂ)⁻¹ * k.val x) ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : G →* (H →L[ℂ] H)) (hπ : IsContinuousRepresentation π),
      (∀ g v w, ⟪π g v, π g w⟫_ℂ = ⟪v, w⟫_ℂ) →
      (∀ a v, π (j a) v = (ε a : ℂ) • v) →
      let T := integratedManifoldTestAction 𝓘(ℝ, E) π hπ μ
      T k = (T s).adjoint ∘L T s

end Langlands.KazhdanPatterson
