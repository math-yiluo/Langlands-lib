import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Langlands.TraceFormula.RestrictedTensor.Trace

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace
open Langlands.UnitaryOccurrence

set_option maxHeartbeats 1000000 in
/-- Compressing actual finite tests to an isotypic summand gives the local
product. Ambient trace-class estimates then hold after some nonzero operator
commuting with the other action. -/
def KPFiniteTestRestrictionStatement : Prop :=
  ∀ (H G : Type) [Group H] [Group G]
    (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (σ : H →* (E →L[ℂ] E)) (π : G →* (E →L[ℂ] E)) (R : G →* (F →L[ℂ] F)),
    (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ h g, Commute (σ h) (π g)) →
    ∀ j : E →L[ℂ] F, j.adjoint ∘L j = 1 → (∀ g x, j (π g x) = R g (j x)) →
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
    ∀ (hn' : ∀ g x, ‖R g x‖ = ‖x‖) (hc' : ∀ v x, Continuous fun g => R (ι v g) x)
      (K : Subgroup G),
    let P := (fixedSpace π K).starProjection
    let P' := (fixedSpace R K).starProjection
    P ≠ 0 → (∀ v g, Commute P (π (ι v g))) →
    ∀ (L : E →L[ℂ] E) (L' : F →L[ℂ] F), (∀ g, Commute L (π g)) → L' ∘L j = j ∘L L →
    let l := (Finset.univ : Finset S).toList
    let T := fun (f : ∀ v, SchwartzBruhat (D v)) =>
      (l.map fun v => heckeOperator (μ v) R (ι v) hn' (hc' v) (f v)).prod ∘L (L' ∘L P')
    (∀ f, j.adjoint ∘L T f ∘L j = localProd μ π ι hn hc (fun v => (ha v).1) l
      (fun v => Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v)) ∘L (L ∘L P)) ∧
    ((∀ f, IsTraceClass (T f)) →
      ∃ Z : E →L[ℂ] E, Z ≠ 0 ∧ (∀ h, Commute Z (σ h)) ∧ IsTraceClass (Z ∘L L))

end Langlands.KazhdanPatterson
