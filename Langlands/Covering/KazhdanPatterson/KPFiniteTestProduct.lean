import Langlands.TraceFormula.RestrictedTensor.Trace

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals

variable {A : Type} [Group A] {S : Type} [Fintype S] [DecidableEq S]
  {G : S → Type} [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
  [∀ p, IsTopologicalGroup (G p)] [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
  [∀ p, SecondCountableTopology (G p)] (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : A →* (E →L[ℂ] E)) (j : ∀ p, G p →* A) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
  (hc : ∀ p x, Continuous fun g => π (j p g) x)

/-- The ordered product of the integrated local tests on the Hilbert space. -/
def kpFiniteTestProduct (f : ∀ p, SchwartzBruhat (G p)) : E →L[ℂ] E :=
  (Finset.univ.toList.map fun p => heckeOperator (μ p) π (j p) hn (hc p) (f p)).prod

variable [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
  [∀ p, TotallyDisconnectedSpace (G p)] {V : S → Type} [∀ p, AddCommGroup (V p)]
  [∀ p, Module ℂ (V p)] {ρ : ∀ p, Representation ℂ (G p) (V p)}

/-- A trace-class family obtained by applying all finite tests to a common
commuting operator has trace proportional to the product of local characters. -/
theorem exists_kpFiniteTestProduct_trace (hρ : ∀ p, IsAdmissible (ρ p))
    (hirr : ∀ p, (ρ p).IsIrreducible) (hs : ∀ p, OccurrencesSeparate π (j p) (ρ p))
    (hcomm : ∀ p q, p ≠ q → ∀ g h, π (j p g) ∘L π (j q h) = π (j q h) ∘L π (j p g))
    (L : E →L[ℂ] E) (hL : ∀ p g, L ∘L π (j p g) = π (j p g) ∘L L)
    (ht : ∀ f, IsTraceClass (kpFiniteTestProduct μ π j hn hc f ∘L L)) :
    ∃ a : ℂ, ∀ f, operatorTrace (kpFiniteTestProduct μ π j hn hc f ∘L L) =
      a * ∏ p, Character.distribution (μ p) (ρ p) (hρ p) (f p) := by
  have hr (p : S) : ∃ (ψ : Module.Dual ℂ (V p)) (u : V p), ψ u = 1 ∧
      IsSmoothFiniteRank (ρ p) (ψ.smulRight u) := by
    obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (hirr p)
    obtain ⟨K, hK, ψ, u, hr, h1⟩ := exists_rankOne_of_ne_zero (hρ p).1 hv
    exact ⟨ψ, u, h1, hr.isSmoothFiniteRank hK⟩
  choose ψ u hψ he using hr
  let l := (Finset.univ : Finset S).toList
  let Y := localProd μ π j hn hc (fun p => (hρ p).1) l
  have hy (f : ∀ p, SchwartzBruhat (G p)) : kpFiniteTestProduct μ π j hn hc f =
      Y (fun p => Hecke.integratedAction (μ p) (ρ p) (hρ p).1 (f p)) := by
    unfold kpFiniteTestProduct Y localProd l
    congr 1
    exact List.map_congr_left fun p _ =>
      (localOperator_integratedAction (μ p) π (j p) hn (hc p) (hρ p).1 (hs p) (f p)).symm
  refine ⟨operatorTrace (Y (fun p => (ψ p).smulRight (u p)) ∘L L), fun f => ?_⟩
  have htc (z : ∀ p, Module.End ℂ (V p))
      (hz : ∀ p ∈ l, IsSmoothFiniteRank (ρ p) (z p) ∧ (ψ p).smulRight (u p) ∘ₗ z p = z p) :
      IsTraceClass (Y z ∘L L) := by
    have hH (p : S) := isHeckeOperator_of_isSmoothFiniteRank (μ p) (hρ p) (hirr p)
      (hz p (by simp [l])).1
    unfold IsHeckeOperator at hH
    choose g hg using hH
    have ht' := ht g
    rw [hy, funext hg] at ht'
    exact ht'
  let y := fun p => Hecke.integratedAction (μ p) (ρ p) (hρ p).1 (f p)
  have htr := (localProd_trace μ π j hn hc hρ hirr hs hcomm
    (fun p => ContinuousMulEquiv.refl _) (fun p => LinearEquiv.refl ℂ (V p)) (fun _ _ _ => rfl)
    hψ he (y := y) (fun p => Character.finiteRankIntegratedAction (μ p) (ρ p) (hρ p) (f p)) l
    (fun p _ => isSmoothFiniteRank_integratedAction (μ p) (hρ p).1 (f p)) (fun _ _ => rfl)
    (Finset.nodup_toList _) L (fun p _ z hz => localOperator_commute (μ p) π (j p) hn (hc p)
      (hρ p).1 (hs p) (isHeckeOperator_of_isSmoothFiniteRank (μ p) (hρ p) (hirr p) hz) L (hL p)) htc).2
  unfold l at htr
  rw [Finset.prod_map_toList] at htr
  rw [hy, mul_comm]
  simp only [Character.distribution_apply]
  exact htr

end Langlands.KazhdanPatterson
