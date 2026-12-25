import Langlands.Endoscopy.CoTempered.MixedComponentTableModel
import Langlands.Endoscopy.CoTempered.MixedActionProof
import Langlands.Endoscopy.CoTempered.MixedHeadProof
import Langlands.Endoscopy.CoTempered.MixedRealizationProof
import Langlands.Endoscopy.CoTempered.MixedAubertProof
import Langlands.Endoscopy.Classification.ActsOfALIRProof

/-! # From the common duality and standard characters to the marked table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet MixedReplacement MixedEndpoint
open PacketTable.Transfers.Operators
open scoped Classical
universe u g r i o w t v k a l h₀ f s₀ y₁ z₁
namespace MixedComponentTableModel

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {W : Type w} {x y z : Key K}
    {p : B.Presentation x} {N : p.Counts} {q : B.Presentation y} {H : q.Counts}
    {h : B.Presentation z} {L : h.Counts}

private theorem distinct (one : q.t = 1) : (B.P q.residual).group ≠ (B.P y).group := by
  intro eq
  have eg := congrArg B.index eq
  rw [B.group_eq, B.group_eq] at eg
  have hb := q.balance
  rw [← eg, List.sum_ofFn] at hb
  have hpos : 0 < ∑ j, B.C.dim (q.gl j) := Finset.sum_pos
    (fun j _ => Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _))
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  omega

private theorem component (one : p.t = 1) (j : {j // B.C.goodType (B.P x).group (p.gl j)}) :
    p.component p.flipAll = e (p.places (.inr (j,false))) := by
  let : Subsingleton (Fin p.t) := by rw [one]; infer_instance
  let : Unique {j // B.C.goodType (B.P x).group (p.gl j)} := uniqueOfSubsingleton j
  simp only [PacketTable.Presentation.component, PacketTable.Presentation.flipAll, map_zero,
    zero_add, one_smul, Fintype.sum_unique]
  rw [Subsingleton.elim (default : {j // B.C.goodType (B.P x).group (p.gl j)}) j]

private theorem occurrence {M : MixedBlocks W} (A : MixedAction R p N q H h L M)
    (j : N.Occ) (i : (B.packet h.residual).Occ)
    (hi : A.J.residual ((B.packet p.residual).label j.1) = A.F.quotient i) :
    Nonempty (B.packet z).Occ := by
  have act := mixedAction mixedHead mixedRealization mixedAubert finiteActionOrder actsOfALIR
    R p N q H h L M A
  obtain ⟨_,l,_⟩ := act.2.2.2 j i hi
  exact ⟨L.matchOcc ⟨i,l⟩⟩

private theorem extension {D : TableLabels B W} (E : MixedTable.Fiber D h.residual)
    (U : MixedTable.Fiber D z) (j : {j // B.C.goodType (B.P z).group (h.gl j)}) (one : h.t = 1)
    {c : W × ℕ} (keep : ∀ i, D.label z (h.keep i) = D.label h.residual i)
    (add : ∀ s, D.label z (h.places (.inr (j,s))) = c)
    (v : (B.packet h.residual).Occ) (u : (B.packet z).Occ) :
    (U.occ u).param D = (E.occ v).param D + Multiset.replicate 2 c := by
  let : Unique {j // B.C.goodType (B.P z).group (h.gl j)} :=
    ⟨⟨j⟩,fun j' => Subtype.ext (Fin.ext (by omega))⟩
  change Finset.univ.val.map (D.label z) = Finset.univ.val.map (D.label h.residual) + _
  rw [← Multiset.map_univ_val_equiv h.places, Multiset.map_map, ← Finset.univ_disjSum_univ,
    Finset.val_disjSum, Multiset.map_disjSum]
  congr 1
  · exact Multiset.map_congr rfl (fun i _ => keep i)
  · refine Eq.trans (Multiset.map_congr rfl (g := fun _ => c) ?_) ?_
    · rintro ⟨l,s⟩ _
      have : l = j := Subsingleton.elim _ _
      subst l
      exact add s
    · simp

private theorem covers [DecidableEq W] {T : JacquetTable B W} {A : MixedTail.Scope T.spectrum}
    (reads : MixedTableScope.Reads (T := T) A)
    (E : MixedTable.Fiber T.L x) (F : MixedHead.Family B x y)
    {I : Module.End ℕ (TableIrr B →₀ ℕ)} (agree : MixedTableScope.Agrees (T := T) E F I)
    (support : ∀ (τ : TableOcc B) z, I (atom τ.code) z ≠ 0 → A.mem τ)
    (j : (B.packet x).Occ) : E.Covers F I ((E.occ j).param T.L) := by
  have hn := reads.factors E F I agree j (F.quotient j) (by rw [F.once]; exact one_ne_zero)
  exact reads.covers E F I agree j (support _ _ hn) support

end MixedComponentTableModel
open MixedComponentTableModel

set_option maxHeartbeats 4600000 in
theorem mixedComponentTableModel : MixedComponentTableModelStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀,f,s₀,y₁,z₁} := by
  intro top replacement V grp topol K B J Λ S R W inst ok c C dual hρ hg x y z p N q H h L A
    d I T sel X U s mark M hc self factors line family p₀ prime F P neg embed D
  let j : N.Occ := ⟨sel.occ,s⟩
  have inv₀ (v) : I.P.dual (A.J.residual v) = v := by
    have e := I.inverse (A.J.residual v)
    rw [← D.residual,Equiv.symm_apply_apply] at e
    exact (eq_of_heq (Sigma.mk.inj e).2).symm
  have pull (v) : I.run.U.symm ⟨(B.P y).group,A.J.ambient v⟩ = ⟨(B.P x).group,v⟩ := by
    rw [← D.ambient,Equiv.symm_apply_apply]
  have read (v) : I.run.U.symm ⟨(B.P y).group,v⟩ = ⟨(B.P x).group,T.dual v⟩ := by
    have e := pull ((B.packet x).label (N.matchOcc j))
    rw [I.source] at e ⊢
    exact Sigma.ext (Sigma.mk.inj e).1 (D.duality v).symm
  have inv (v) : T.dual (A.J.ambient v) = v := by
    exact eq_of_heq (Sigma.mk.inj ((read _).symm.trans (pull v))).2
  have head : A.J.residual ((B.packet p.residual).label j.1) = A.F.quotient sel.j := by
    rw [family]
    exact I.P.dual.injective ((inv₀ _).trans sel.label)
  obtain ⟨u⟩ := occurrence A j sel.j head
  have eq := extension I.E D.ext D.good D.one D.keep D.added sel.j u
  rw [sel.param] at eq
  refine ⟨family,inv₀,inv,read,D.amb,D.inputs,D.ext,D.one,D.good,D.keep,D.added,?_,distinct D.single,
    ?_,?_,D.enlarged,?_⟩
  · rw [component M.one D.old, ← D.move, AddEquiv.symm_apply_apply]
    exact D.erase
  · rw [← sel.param]
    exact covers D.reads I.E A.F D.standard₀ D.support sel.j
  · rw [← eq]
    exact covers D.reads D.ext A.V D.standard D.support u
  · intro block ht
    obtain ⟨pos⟩ := D.positive block ht
    have fa := congrArg StarFactors.a factors
    have fb := congrArg StarFactors.b factors
    exact top replacement A I D.ext sel mark hc self fa fb line family inv₀ pull block ht neg embed pos

end Langlands.Endoscopy.CoTempered
