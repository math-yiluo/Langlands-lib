import Langlands.Endoscopy.Classification.TerminalLists
import Langlands.Endoscopy.Classification.JoinedReduction

/-! # Comparing positive presentations through terminal refinements -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet CoTempered SimultaneousTransfer
open Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
universe u v w i g r o a l b c d

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- The catalog inputs for refining self-dual presentations. -/
structure RefinementRange (B : PacketTable.{u,v,w,i,g,r,o} K) : Prop where
  semisimple : SemisimpleParameters K
  presents : ∀ y, B.Presents y
  standard : StandardRange B
  fixed : ∀ y b, B.C.goodType (B.P y).group b → B.C.dualConj b = b
  injective : Function.Injective B.C.dualConj

theorem RefinementRange.align (F : B.RefinementRange) (q : B.Presentation x)
    (n : B.Presentation q.residual) : q.Aligned n :=
  fun j => (F.standard.sign x q.residual ⟨q.same,_,q.balance⟩ (n.gl j)).symm

namespace Transfers.Operators
open Presentation JoinedTrace
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}

/-- Compare operators along a single proper refinement and between terminal presentations. -/
structure RefinementOperators (R : D.Operators) (x : Key K) : Prop where
  step : ∀ (q : B.Presentation x), 0 < q.t → ∀ n : B.Presentation q.residual, n.t = 1 →
    ∀ h : q.Aligned n, R.ActionLaws n ∧ R.BlockSwaps (joined h) ∧
      ∃ A : Stages R h, Inner A ∧ Outer A
  terminal : ∀ (q p : B.Presentation x), 0 < q.t → 0 < p.t →
    B.TerminalResidual q.residual → B.TerminalResidual p.residual →
    (q.Reordered p ∨ q.PlaneChange p ∨ p.PlaneChange q) →
      ∃ E : R.OccurrenceResolution q p, E.OnGenerators

namespace RefinementOperators
variable (H : R.RefinementOperators x) (F : B.RefinementRange)
    (laws : ∀ q : B.Presentation x, R.ActionLaws q)
    (lower : ∀ y : Key K, y.G.Smaller x.G → R.ALIR y)
include H F laws lower

theorem refine_positive (q : B.Presentation x) (hq : 0 < q.t) :
    ∃ p : B.Presentation x, 0 < p.t ∧ B.TerminalResidual p.residual ∧
      R.TraceLift q p ∧ R.TraceLift p q := by
  by_cases t : B.TerminalResidual q.residual
  · exact ⟨q,hq,t,TraceLift.refl R q,TraceLift.refl R q⟩
  have rem := pairRemoval_of_range F.standard (F.fixed q.residual)
  rw [rem.terminal_iff F.injective] at t
  push Not at t
  obtain ⟨n,one⟩ := t
  have h := F.align q n
  obtain ⟨ln,sw,A,hi,ho⟩ := H.step q hq n one h
  have low := lower q.residual (q.proper hq).smaller
  have hj : 0 < (joined h).t := by change 0 < n.t + q.t; omega
  have lt : (joined h).residual.G.degree < q.residual.G.degree :=
    (n.proper (by omega)).smaller
  obtain ⟨p,hp,ht,l,r⟩ := refine_positive (joined h) hj
  exact ⟨p,hp,ht,(TraceLift.join A hi ho (laws q) (laws _) low ln).trans l,
    r.trans (TraceLift.split A hi ho (laws q) (laws _) low ln sw)⟩
termination_by q.residual.G.degree

theorem lift (q p : B.Presentation x) (hq : 0 < q.t) (hp : 0 < p.t) : R.TraceLift q p := by
  obtain ⟨s,hs,ts,l,_⟩ := H.refine_positive F laws lower q hq
  obtain ⟨z,hz,tz,_,r⟩ := H.refine_positive F laws lower p hp
  obtain ⟨E,gen⟩ := H.terminal s z hs hz ts tz (terminal_cases F.semisimple F.presents ts tz)
  exact (l.trans (TraceLift.of_generators E gen (laws s) (laws z))).trans r

end RefinementOperators
end Transfers.Operators
end PacketTable

namespace LocalSystem
open PacketTable.Transfers.Operators
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}
    {ψ : G.Param}

theorem positive_lift (below : (L.componentClaims C).Below G)
    (cat : (L.table G.extension).RefinementRange)
    (ops : (L.ops G.extension).InductionOperators (G.key ψ))
    (H : (L.ops G.extension).RefinementOperators (G.key ψ))
    (q z : (L.table G.extension).Presentation (G.key ψ)) (hq : 0 < q.t) (hz : 0 < z.t) :
    (L.ops G.extension).TraceLift q z := by
  have low {K : Option (Quadratic (localWeilGroup F))} (y : Key K) (hy : y.G.Smaller G) :
      (L.ops K).ALIR y := by
    obtain ⟨J,rfl,φ⟩ := y
    obtain ⟨_,_,_,_,_,_,_,allJ,_⟩ := below J hy
    exact (allJ φ).2
  exact H.lift cat ops.laws low q z hq hz

end LocalSystem
end Langlands.Endoscopy.Classification
