import Langlands.TraceFormula.RestrictedTensor.Trace

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace

set_option maxHeartbeats 800000 in
/-- Factorization of a trace with specified local tests and an idempotent for
the remaining finite places. The archimedean occurrence is fixed independently. -/
def KPFiniteProductTraceStatement : Prop :=
  ∀ (H G : Type) [Group H] [Group G]
    (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (σ : H →* (E →L[ℂ] E)) (π : G →* (E →L[ℂ] E)) (τ : H →* (F →L[ℂ] F)),
    (∀ h x y, ⟪σ h x, σ h y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ h x y, ⟪τ h x, τ h y⟫_ℂ = ⟪x, y⟫_ℂ) → IsTopologicallyIrreducible τ →
    (∀ h g, Commute (σ h) (π g)) →
    (∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ g, ∀ x ∈ N, π g x ∈ N) →
      (∀ h, ∀ x ∈ N, σ h x ∈ N) → N = ⊥ ∨ N = ⊤) →
    ∀ j : F →L[ℂ] E, j ≠ 0 → (∀ h x, j (τ h x) = σ h (j x)) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (D : S → Type) [∀ v, Group (D v)]
      [∀ v, TopologicalSpace (D v)] [∀ v, IsTopologicalGroup (D v)] [∀ v, T2Space (D v)]
      [∀ v, LocallyCompactSpace (D v)] [∀ v, TotallyDisconnectedSpace (D v)]
      [∀ v, SecondCountableTopology (D v)] [∀ v, MeasurableSpace (D v)] [∀ v, BorelSpace (D v)]
      (μ : ∀ v, Measure (D v)) [∀ v, (μ v).IsHaarMeasure] (ι : ∀ v, D v →* G)
      (V : S → Type) [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
      (ρ : ∀ v, Representation ℂ (D v) (V v)) (ha : ∀ v, IsAdmissible (ρ v))
      (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ v x, Continuous fun g => π (ι v g) x),
    (∀ v, (ρ v).IsIrreducible) → (∀ v, OccurrencesSeparate π (ι v) (ρ v)) →
    (∀ v w, v ≠ w → ∀ g h, Commute (π (ι v g)) (π (ι w h))) →
    ∀ P : E →L[ℂ] E, P ≠ 0 → P ∘L P = P → (∀ h, Commute P (σ h)) →
    (∀ v g, Commute P (π (ι v g))) →
    let l := (Finset.univ : Finset S).toList
    (∀ g, ∃ (y : ∀ v, D v) (c : ℂ), P * π g * P =
      c • ((l.map fun v => π (ι v (y v))).prod * P)) →
    ∀ (X : E →L[ℂ] E) (Y : F →L[ℂ] F), (∀ g, Commute X (π g)) → Commute X P →
      X ∘L j = j ∘L Y → IsTraceClass Y →
    ∀ f : ∀ v, SchwartzBruhat (D v),
    let Z := localProd μ π ι hn hc (fun v => (ha v).1) l
      (fun v => Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v)) ∘L (X ∘L P)
    IsTraceClass Z ∧ operatorTrace Z =
      (∏ v, Character.distribution (μ v) (ρ v) (ha v) (f v)) * operatorTrace Y

end Langlands.KazhdanPatterson
