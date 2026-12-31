import Langlands.Stabilization.Local.Archimedean.RealEpsilon

/-! # Gluing the compact correction and evaluating epsilon (MW IX.8.3) -/

noncomputable section
open Classical Finset Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean
namespace RealKData

universe w r k l p z x b y u a j t
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} (S : D.Locus)

private lemma compact_sum {I : Type*} [Fintype I] {v : I → D.V ⊥}
    (hv : ∀ i, D.FullCompact (v i)) : D.FullCompact (∑ i, v i) := by
  intro p
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => hv i p

/-- Localize the sum of the theta difference and each local invariant representative.
Only the compact defect needs a support bound. -/
private lemma glue_component (link : D.ComponentLink) (bound : D.CompactBound)
    (loc : S.LocalRepresentatives) (part : S.Partitions) (f : C.Q) (p : D.K) :
    ∃ q, D.FullCompact q ∧
      (∀ t, t ≠ p → ∀ δ ∈ (D.chart t).regular, (D.chart t).eval δ q = 0) ∧
      ∀ δ ∈ (D.chart p).regular, ∀ d, D.transfer d = (D.chart p).embed δ →
        (D.chart p).eval δ q = D.compactDefect d f := by
  obtain ⟨H, hH, hb⟩ := bound f p
  choose U hopen hin hloc using loc f p
  choose q hq using hloc
  obtain ⟨n, pt, ρ, mul, compact, away, here, subord, unity⟩ := part p H hH U hopen hin
  let piece (i : Fin n) := mul i (D.thetaDefect f + q (pt i))
  refine ⟨∑ i, piece i, compact_sum (fun i => compact i _), ?_, ?_⟩
  · intro t ht δ hδ
    rw [map_sum]
    exact sum_eq_zero fun i _ => away i _ t ht δ hδ
  intro δ hδ d hd
  have heq (i : Fin n) : (D.chart p).eval δ (piece i) = ρ i δ * D.compactDefect d f := by
    unfold piece
    rw [here i _ δ hδ]
    by_cases ha : (D.O p).M.Avoids δ (U (pt i))
    · rw [subord i δ hδ ha, zero_mul, zero_mul]
    · rw [map_add, (hq (pt i)).2.2 δ hδ ha d hd, link p δ hδ d hd f]
  rw [map_sum, sum_congr rfl (fun i _ => heq i), ← Finset.sum_mul]
  by_cases ha : (D.O p).M.Avoids δ H
  · rw [hb δ hδ ha d hd, mul_zero]
  · rw [unity δ hδ ha, one_mul]

/-- Sum the component contributions to obtain a compact correction for each input. -/
lemma Locus.glue (link : D.ComponentLink) (bound : D.CompactBound)
    (loc : S.LocalRepresentatives) (part : S.Partitions) : D.AdmitsCorrection := by
  intro f
  choose q hcompact away here using glue_component S link bound loc part f
  refine ⟨∑ p, q p, compact_sum hcompact, ?_⟩
  intro p δ hδ d hd
  rw [map_sum, sum_eq_single_of_mem p (mem_univ p)]
  · exact here p δ hδ d hd
  · exact fun t _ ht => away t p (Ne.symm ht) δ hδ

/-- Subtracting the theta difference recovers the invariant defect on every presentation. -/
lemma realizes_epsilon (link : D.ComponentLink) (h : D.AdmitsCorrection) (f : C.Q) :
    D.Realizes f (D.epsilon h f) := by
  intro p δ hδ d hd
  have hc : D.Correction f (D.correction h f) := (h f).choose_spec
  rw [epsilon, map_sub, hc.2 p δ hδ d hd, link p δ hδ d hd f, add_sub_cancel_left]

include S in
private lemma eq_of_presentations {q q' : D.V ⊥}
    (heq : ∀ p, ∀ δ ∈ (D.chart p).regular, ∀ d, D.transfer d = (D.chart p).embed δ →
      (D.chart p).eval δ q = (D.chart p).eval δ q') : q = q' := by
  apply S.separates
  intro p δ hδ
  obtain ⟨d, hd⟩ := S.present p δ hδ
  exact heq p δ hδ d hd

include S in
private lemma orbital_linear (v : C.Q → D.V ⊥) (row : (∀ e, D.U e) → (C.Q →ₗ[ℂ] ℂ))
    (eq : ∀ f p, ∀ δ ∈ (D.chart p).regular, ∀ d, D.transfer d = (D.chart p).embed δ →
      (D.chart p).eval δ (v f) = row d f) : IsLinearMap ℂ v := by
  constructor
  · intro f g
    apply eq_of_presentations S
    intro p δ hδ d hd
    rw [eq _ p δ hδ d hd, map_add, map_add, eq f p δ hδ d hd, eq g p δ hδ d hd]
  · intro c f
    apply eq_of_presentations S
    intro p δ hδ d hd
    rw [eq _ p δ hδ d hd, map_smul, map_smul, eq f p δ hδ d hd]

end RealKData
open RealKData

/-- Global construction, orbital characterization and preliminary decomposition of epsilon. -/
theorem realEpsilon : RealEpsilonStatement := by
  intro A C W _ _ D S link bound loc part cusp fin
  refine ⟨S.glue link bound loc part, fun h => ?_⟩
  have spec (f : C.Q) : D.Correction f (D.correction h f) := (h f).choose_spec
  have rep := realizes_epsilon link h
  refine ⟨orbital_linear S _ D.defect rep, orbital_linear S _ D.compactDefect
    (fun f => (spec f).2), fun f => ?_⟩
  have ce : S.Cusp (D.epsilon h f) := by
    intro p δ hδ hn
    obtain ⟨pt, hpt⟩ := S.meets p δ hδ
    obtain ⟨U, ho, hu, q, _, hq, heq⟩ := loc f p pt
    obtain ⟨d, hd⟩ := S.present p δ hδ
    rw [rep f p δ hδ d hd, ← heq δ hδ (hpt U ho hu) d hd, hq p δ hδ hn]
  have cc : S.Cusp (D.correction h f) := by
    intro p δ hδ hn
    have e := ce p δ hδ hn
    rw [RealKData.epsilon, map_sub, cusp f p δ hδ hn, sub_zero] at e
    exact e
  refine ⟨ce, cc, ?_, ?_, ?_⟩
  · intro q
    refine ⟨fun hq => eq_of_presentations S ?_, fun e => e.symm ▸ rep f⟩
    intro p δ hδ d hd
    exact (hq p δ hδ d hd).trans (rep f p δ hδ d hd).symm
  · intro q
    refine ⟨fun hq => eq_of_presentations S ?_, fun e => e.symm ▸ spec f⟩
    intro p δ hδ d hd
    exact (hq.2 p δ hδ d hd).trans ((spec f).2 p δ hδ d hd).symm
  · refine ⟨D.correction h f, -D.thetaDefect f, (spec f).1, cc, ?_, ?_,
      sub_eq_add_neg _ _⟩
    · intro p
      rw [map_neg]
      exact (D.O p).M.finiteClasses.neg_mem (fin f p)
    · intro p δ hδ hn
      rw [map_neg, cusp f p δ hδ hn, neg_zero]

end Langlands.Stabilization.Local.Archimedean
