import Langlands.Endoscopy.Classification.PlaneOperators

/-! # Trace comparison via presentations with no repeated self-dual residual block -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Presentation JoinedTrace Reordering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}

/-- Operator identities for removing a single pair, moving a retained split plane
into the GL list, and reordering when no self-dual pair is left. -/
structure ReductionOperators (R : D.Operators) (x : Key K) : Prop where
  swaps : ∀ q : B.Presentation x, 0 < q.t → R.BlockSwaps q
  step : ∀ (q : B.Presentation x), 0 < q.t → ∀ n : B.Presentation q.residual, n.t = 1 →
    ∀ h : q.Aligned n, R.ActionLaws n ∧ ∃ A : Stages R h, Inner A ∧ Outer A
  plane : ∀ (q p : B.Presentation x), 0 < q.t → 0 < p.t → p.residual.G = Index.splitEven 0 →
    ∀ b, B.PlanePair q.residual b → p.glList = q.glList + {b} →
      (∀ j, ¬ B.C.goodType (B.P x).group (p.gl j) → ∀ c, R.pairedOp p c (p.reflGen j) = 1) ∧
      ∃ E : R.OccurrenceResolution q p,
        PlaneOperators.{u,v,w,i,g,r,o,a} (R := R) (p := p) (q := q) E b
  reorder : ∀ (q p : B.Presentation x), 0 < q.t → 0 < p.t →
    ¬ B.RepeatedSelfDual q.residual → ∀ (h : p.residual = q.residual) (σ : Fin q.t ≃ Fin p.t),
    (∀ j, p.gl (σ j) = q.gl j) → ∃ E : Equivalences R q p h, Reflects E σ

namespace ReductionOperators
variable (A : ReductionOperators.{u,v,w,i,g,r,o,a} R x) (F : B.RefinementRange)
    (nt : ¬ x.G.Tempered x.ψ) (laws : ∀ q : B.Presentation x, R.ActionLaws q)
    (lower : ∀ y : Key K, y.G.Smaller x.G → R.ALIR y)
include A F nt laws lower

theorem reduce (q : B.Presentation x) (hq : 0 < q.t) :
    ∃ p : B.Presentation x, 0 < p.t ∧ ¬ B.RepeatedSelfDual p.residual ∧
      R.TraceLift q p ∧ R.TraceLift p q := by
  by_cases t : B.RepeatedSelfDual q.residual
  · obtain ⟨b,he,hc⟩ := t
    have rem := pairRemoval_of_range F.standard (F.fixed q.residual)
    rcases rem.single_or_plane F.injective he hc with hb | ⟨n,one,_⟩
    · obtain ⟨p,hp,ha⟩ := absorb_plane F.standard (F.presents x) nt hb
      refine ⟨p,hp,ha.no_repeated,?_⟩
      obtain ⟨zero,c,hc,eq⟩ := ha
      obtain ⟨bad,E,act⟩ := A.plane q p hq hp zero c hc eq
      exact PlaneOperators.lifts.{u,v,w,i,g,r,o,a} (R := R) (q := q) (p := p) (E := E)
        (b := c) act hc eq zero F.standard (A.swaps q hq) (A.swaps p hp) (laws q) (laws p) bad
    have h := F.align q n
    obtain ⟨ln,Y,hi,ho⟩ := A.step q hq n one h
    have low := lower q.residual (q.proper hq).smaller
    have hj : 0 < (joined h).t := by change 0 < n.t + q.t; omega
    have lt : (joined h).residual.G.degree < q.residual.G.degree :=
      (n.proper (by omega)).smaller
    obtain ⟨p,hp,nonrep,l,r⟩ := reduce (joined h) hj
    exact ⟨p,hp,nonrep,(TraceLift.join Y hi ho (laws q) (laws _) low ln).trans l,
      r.trans (TraceLift.split Y hi ho (laws q) (laws _) low ln (A.swaps _ hj))⟩
  exact ⟨q,hq,t,TraceLift.refl R q,TraceLift.refl R q⟩
termination_by q.residual.G.degree

theorem lift (q p : B.Presentation x) (hq : 0 < q.t) (hp : 0 < p.t) : R.TraceLift q p := by
  obtain ⟨s,hs,ts,l,_⟩ := A.reduce F nt laws lower q hq
  obtain ⟨z,hz,tz,_,r⟩ := A.reduce F nt laws lower p hp
  have a : s.TerminalList s.glList := .inl ⟨ts,rfl⟩
  have b : z.TerminalList z.glList := .inl ⟨tz,rfl⟩
  obtain ⟨h,σ,hsig⟩ := reordered F.semisimple F.presents (a.unique b)
  obtain ⟨E,act⟩ := A.reorder s z hs hz ts h.symm σ hsig
  have gen := Reordering.generators E σ hsig act (A.swaps s hs) (laws s) (laws z)
  exact (l.trans (TraceLift.of_generators _ gen (laws s) (laws z))).trans r

end ReductionOperators
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
