import Langlands.Covering.KazhdanPatterson.KPArchTestSquareStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteWordComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceSum

/-! # Extending the covering word expansion from squares to arbitrary tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson
open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open RankTwoMoments
open scoped Manifold ContDiff _root_.InnerProductSpace Classical

/-- A square expansion with a linear operator on archimedean tests extends
across the correlation span. The same outside fibre works for every test. -/
def KPArchWordExtensionStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type} [Group A] [Fintype A]
    (j : A →* G) (ε : A →* ℂˣ),
  let T := ManifoldTestFunction 𝓘(ℝ, E) G
  let C := kpManifoldCorrelation (E := E) μ
  let B := kpArchTestSquare (E := E) μ j ε
  (∀ b : T, b ∈ Submodule.span ℂ (Set.range C)) →
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Set (Submodule ℂ H)) (W I F : Type) (i : I → Submodule ℂ H)
    (z : Submodule ℂ H → W → Pair) (y : W → Pair) (d : I → ℝ) (a : F → I → ℂ),
    (∀ k, ∃ f, a f k ≠ 0) →
  ∀ (Z : ℝ → F → T →ₗ[ℂ] (H →L[ℂ] H)) (J : List (W × ℕ × ℤ) → (H →L[ℂ] H))
    (c : List (W × ℕ × ℤ) → ℂ),
  let t := fun (L : H →L[ℂ] H) l => c l * operatorTrace (J l ∘L L)
  (∀ r f s, Z r f (B s) = Z r f (C s)) →
  ∀ p : I → T → ℂ, (∀ k, KPManifoldTraceFactor 𝓘(ℝ, E) μ (p k)) →
    (∀ r f s, let L := Z r f (C s)
               let w := kpDiscreteTraceWeight D L
               IsTraceClass L ∧ KPDiscreteWordSum z w (t L) ∧ KPDiscreteWordFibre z w y i ∧
               ∀ k, w (i k) = if d k = r then a f k * p k s else 0) →
    ∃ P : I → T →ₗ[ℂ] ℂ, (∀ k s, P k (C s) = p k s ∧ P k (B s) = p k s) ∧
      (∀ k, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
        (σ : G →* (V →L[ℂ] V)) (hσ : IsContinuousRepresentation σ),
        (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible σ ∧
        ∀ b : T, let L := integratedManifoldTestAction 𝓘(ℝ, E) σ hσ μ b
                 IsTraceClass L ∧ P k b = operatorTrace L) ∧
      ∀ r f b, let L := Z r f b
               let w := kpDiscreteTraceWeight D L
               IsTraceClass L ∧ KPDiscreteWordSum z w (t L) ∧ KPDiscreteWordFibre z w y i ∧
               (∀ k, w (i k) = if d k = r then a f k * P k b else 0) ∧
               Summable (fun k => if d k = r then a f k * P k b else 0)

end Langlands.KazhdanPatterson
