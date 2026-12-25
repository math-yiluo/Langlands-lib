import Langlands.Stabilization.Local.EpsilonExterior

/-! # Projecting the two compact supports to the semisimple parameters -/

noncomputable section

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted

universe u v w z t r l s h

theorem diagonal : DiagonalStatement.{u,v,w,t} := by
  intro M B Z _ q X V I
  apply LinearMap.ext
  intro f
  have hz : regularDefect M B V I I f.val = 0 := by
    funext i
    change (I - I) (M.orb.compact.eval i.val) f.val = 0
    rw [sub_self]
    rfl
  exact (congrArg (values M V).leftInverse hz).trans (map_zero _)

namespace RegularLinks

variable {L : Type l} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} {D : LinkPair M Γ}
    {Y : Type z} [TopologicalSpace Y] {p : (M ⊥).Index → Y} {P : Parameters (M ⊥) p}
    {V : Set (M ⊥).Index} {I IE : Dist (M ⊥).orb.compact →ₗ[ℂ] Dist (M ⊤).orb.compact}
    {H : Type h} [Group H] [MulAction H (M ⊥).G] (A : RegularLinks D P V I IE H)

theorem disjoint (i : V) {K : Set (M ⊥).G} (hi : p i.val ∉ P.invariant '' K) :
    Disjoint (A.supp (A.reg i)) (saturation H K) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨a, y, hy, rfl⟩
  exact hi ⟨y, hy, (A.invariant a y).symm.trans (A.fibre i _ hx)⟩

include A in
theorem away (hd : D.DefectFormula) {Z : Type t} [TopologicalSpace Z]
    (q : (M ⊤).Index → Z) (X : Set Z) :
    Away (M ⊥) (M ⊤).orb.compact p q X V I IE D.difference := by
  intro f _
  obtain ⟨K, hK, hk⟩ := A.ordinary f
  obtain ⟨S, hS, hs⟩ := A.endoscopic f
  refine ⟨(P.invariant '' K) ∪ (P.invariant '' S),
    (hK.image P.continuous).union (hS.image P.continuous), ?_⟩
  intro i hi h
  let j : V := ⟨i, hi⟩
  have ho : D.cI (A.reg j) f = 0 :=
    hk (A.reg j) (A.disjoint j (K := K) fun h' => h (Or.inl h'))
  have he : D.cIE (A.reg j) f = 0 :=
    hs (A.reg j) (A.disjoint j (K := S) fun h' => h (Or.inr h'))
  have hu := hd (A.reg j) f
  rw [he, ho, A.bottom, sub_zero, zero_add] at hu
  change IE ((M ⊥).orb.compact.eval j.val) f - I ((M ⊥).orb.compact.eval j.val) f = _
  rw [← A.topE j, ← A.top j]
  exact hu

end RegularLinks

theorem exterior : ExteriorStatement.{u,v,w,z,t,r,l,s,h} := by
  intro hw hc hg hp he hm hq hs ht L _ _ _ _ M Γ D Y _ _ p Z _ q X V I IE C H _ _ A
  have hout := A.away (hw hc D).1 q X
  exact ⟨hout, hm (hg.2.2 hs ht) (hp.1 hs) (hp.2 hq) he.1 (he.2 hs)
    (M ⊥) (M ⊤).orb.compact p q X V I IE C D.difference hout⟩

theorem epsilonExterior : EpsilonExteriorStatement.{u,v,w,z,t,r,l,s,h} :=
  ⟨diagonal, exterior⟩

end Langlands.Stabilization.Local.Epsilon
