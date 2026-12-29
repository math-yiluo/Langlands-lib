import Langlands.Stabilization.Local.WeightedReal.SpectralBounds
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.Algebra.HarishChandra.SplitCartanReductive

/-! # Uniform spectral decay from testwise growth and the infinitesimal character -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Algebra.HarishChandra Langlands.RealReductive
open scoped ContDiff Manifold NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Growth of some order for each individual test suffices when the central
operators preserve supports and the parameter controls both spectral variables. -/
def CentralDecayStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] (ι : Type*) : Prop :=
  letI := testTopology E M
  let T := ManifoldTestFunction 𝓘(ℝ, E) M
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), IsSplitCartan H →
    let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)
    ∀ (q : Seminorm ℂ (H →ₗ[ℂ] ℂ)) (Λ : ι → A → H →ₗ[ℂ] ℂ) (χ : ι → A → Z →ₐ[ℂ] ℂ),
      (∀ τ v, IsHarishChandraParameter H (Λ τ v) (χ τ v)) →
      ∀ (m : ι → ℝ≥0) (B : ℝ), 0 < B →
        (∀ τ v, 1 + (m τ : ℝ) + ‖v‖ ≤ B * (1 + q (Λ τ v))) →
      ∀ J : ι → A → T →ₗ[ℂ] ℂ,
        (∀ τ v, Continuous (J τ v)) → (∀ τ f, Continuous (fun v => J τ v f)) →
        (∀ (z : Z) (f : T), ∃ g : T, tsupport g.val ⊆ tsupport f.val ∧
          ∀ τ v, J τ v g = χ τ v z * J τ v f) →
        (∀ f, ∃ (d : ℕ) (C : ℝ), ∀ τ v, ‖J τ v f‖ ≤ C * (1 + (m τ : ℝ) + ‖v‖) ^ d) →
        let F := fun τ f v => J τ v f
        (∀ N : ℕ, ∃ α : Seminorm ℂ T, Continuous α ∧ ∀ τ f v,
          ‖F τ f v‖ * (1 + (m τ : ℝ)) ^ N * (1 + ‖v‖) ^ N ≤ α f) ∧
        (∀ τ f, Integrable (F τ f)) ∧
        (∀ N : ℕ, ∃ β : Seminorm ℂ T, Continuous β ∧ ∀ τ f,
          (∫ v, ‖F τ f v‖) * (1 + (m τ : ℝ)) ^ N ≤ β f ∧
          ∀ X, ‖heightCoefficient (F τ f) X‖ * (1 + (m τ : ℝ)) ^ N ≤ β f) ∧
        ∀ τ X, Continuous (fun f => heightCoefficient (F τ f) X)

end Langlands.Stabilization.Local.WeightedReal
