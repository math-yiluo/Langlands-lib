import Langlands.Endoscopy.Classification.BlockSwaps
import Langlands.Endoscopy.Classification.JoinedTrace

/-! # Reducing joined words to the outer presentation -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {q : B.Presentation x} {n : B.Presentation q.residual} {h : q.Aligned n}

namespace Presentation

theorem joinWeyl_one (h : q.Aligned n) : joinWeyl h 1 1 = 1 := by
  have e := joinWeyl_mul h 1 1 1 1
  rw [one_mul,one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

/-- An arbitrary word is a joined word times a permutation on the right.
The permutation is allowed to mix the two lists. -/
theorem split_joined_word (h : q.Aligned n) (u : (joined h).Word) :
    ∃ (z : n.Word) (w : q.Weyl) (σ : (joined h).blockStabilizer),
      (joined h).word u = (joined h).word (joinWord h z w) * (joined h).permGen σ ∧
      (joined h).component u = q.component ⟨w,n.component z⟩ := by
  let z : n.Word := ⟨⟨fun j => u.flip (Fin.castAdd q.t j),1,fun _ => rfl⟩,u.s₀⟩
  let w : q.Weyl := ⟨fun j => u.flip (Fin.natAdd n.t j),1,fun _ => rfl⟩
  have hf : (joinWord h z w).flip = u.flip := by
    change Fin.append z.flip w.flip = u.flip
    funext j
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := n.t) (n := q.t)).surjective j
    cases a <;> simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
      Fin.append_left,Fin.append_right] <;> rfl
  have hp : (joinWord h z w).perm = 1 := congrArg Weyl.perm (joinWeyl_one h)
  refine ⟨z,w,⟨u.perm,u.preserves⟩,?_,?_⟩
  · refine Prod.ext (mul_one _).symm (Weyl.ext ?_ ?_)
    · change u.flip = (joinWord h z w).flip + (0 : Fin (joined h).t → ZMod 2) ∘
        ⇑(joinWord h z w).perm⁻¹
      funext j
      simp [hf]
    · change u.perm = (joinWord h z w).perm * u.perm
      rw [hp,one_mul]
  · rw [← component_joinWord h z w]
    unfold component
    rw [hf]
    rfl

end Presentation

namespace Transfers.Operators.JoinedTrace
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} (A : Stages R h)

/-- Pull a word back to the outer presentation with the same actual component. -/
theorem reduce_word (hi : Inner A) (ho : Outer A) (lq : R.ActionLaws q)
    (lp : R.ActionLaws (joined h)) (low : R.ALIR q.residual) (ln : R.ActionLaws n)
    (sw : R.BlockSwaps (joined h)) (u : (joined h).Word) :
    ∃ v : q.Word, (joined h).component u = q.component v ∧
      ∀ f, R.value (joined h) u f = R.value q v f := by
  obtain ⟨z,w,σ,he,hc⟩ := split_joined_word h u
  exact ⟨⟨w,n.component z⟩,hc,fun f => (sw.value lp σ he f).trans
    (value A hi ho lq lp low ln z w f).symm⟩

end Transfers.Operators.JoinedTrace

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p m : B.Presentation x}

/-- Each word has a counterpart preserving the component class and the entire trace. -/
def TraceLift (R : D.Operators) (q p : B.Presentation x) : Prop :=
  ∀ u : q.Word, ∃ v : p.Word, p.componentHom (p.word v) = q.componentHom (q.word u) ∧
    ∀ f, R.value q u f = R.value p v f

namespace TraceLift
open JoinedTrace

theorem refl (R : D.Operators) (p : B.Presentation x) : R.TraceLift p p :=
  fun u => ⟨u,rfl,fun _ => rfl⟩

theorem trans (a : R.TraceLift q m) (b : R.TraceLift m p) : R.TraceLift q p := by
  intro u
  obtain ⟨v,hv,ev⟩ := a u
  obtain ⟨w,hw,ew⟩ := b v
  exact ⟨w,hw.trans hv,fun f => (ev f).trans (ew f)⟩

theorem join (A : Stages R h) (hi : Inner A) (ho : Outer A) (lq : R.ActionLaws q)
    (lp : R.ActionLaws (joined h)) (low : R.ALIR q.residual) (ln : R.ActionLaws n) :
    R.TraceLift q (joined h) := by
  intro u
  obtain ⟨v,hv,e⟩ := lift_word A hi ho lq lp low ln u
  exact ⟨v,by rw [componentHom_word,componentHom_word,hv],e⟩

theorem split (A : Stages R h) (hi : Inner A) (ho : Outer A) (lq : R.ActionLaws q)
    (lp : R.ActionLaws (joined h)) (low : R.ALIR q.residual) (ln : R.ActionLaws n)
    (sw : R.BlockSwaps (joined h)) : R.TraceLift (joined h) q := by
  intro u
  obtain ⟨v,hv,e⟩ := reduce_word A hi ho lq lp low ln sw u
  exact ⟨v,by rw [componentHom_word,componentHom_word,hv],e⟩

theorem of_generators (E : R.OccurrenceResolution q p) (e : E.OnGenerators)
    (lq : R.ActionLaws q) (lp : R.ActionLaws p) : R.TraceLift q p := by
  intro u
  have hn : q.word u ∈ Submonoid.closure (Set.range q.residualGen ∪ Set.range q.permGen ∪
      Set.range q.reflGen) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite,q.closure_generators]
    exact Subgroup.mem_top _
  have aux : ∃ b, p.componentHom b = q.componentHom (q.word u) ∧ E.Carries (q.word u) b := by
    refine Submonoid.closure_induction (motive := fun a _ =>
      ∃ b, p.componentHom b = q.componentHom a ∧ E.Carries a b)
      e ⟨1,by rw [map_one,map_one],?_⟩ ?_ hn
    · intro k j v
      rw [pairedOp_one (lq.unit _) (lq.extension _),pairedOp_one (lp.unit _) (lp.extension _)]
      rfl
    rintro a b _ _ ⟨c,hc,ac⟩ ⟨d,hd,bd⟩
    exact ⟨c*d,by rw [map_mul,map_mul,hc,hd],ac.product bd lq lp⟩
  obtain ⟨b,hb,ab⟩ := aux
  obtain ⟨v,rfl⟩ := p.word_surjective b
  exact ⟨v,hb,E.value u v ab⟩

theorem compare (t : R.TraceLift q p) (d : R.Descent p) (u : q.Word) (w : p.Word)
    (e : p.componentHom (p.word w) = q.componentHom (q.word u))
    (f : B.S.Test (B.P x).group) : R.value q u f = R.value p w f := by
  obtain ⟨v,hv,ev⟩ := t u
  refine (ev f).trans ?_
  unfold Operators.value
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [selfMap_eq_pairedOp,selfMap_eq_pairedOp,d.constant _ _ _ (hv.trans e.symm)]

theorem marked (t : R.TraceLift q p) (d : R.Descent p) (u : q.Word) (f : B.S.Test (B.P x).group) :
    R.value q u f = R.markedValue p (q.component u + (B.P x).sArthur) f := by
  apply t.compare d
  rw [componentHom_word,componentHom_word,shiftedWord_class,add_assoc,
    show (B.P x).sArthur + (B.P x).sArthur = 0 from funext fun _ => CharTwo.add_self_eq_zero _,
    add_zero]

theorem descent (t : R.TraceLift q p) (d : R.Descent p) (l : R.ActionLaws q) : R.Descent q := by
  apply l.descent
  intro U hU hi u v hu hv
  obtain ⟨w,hw,ev⟩ := t v
  rw [hv,map_one] at hw
  exact (t.compare d u w (hw.trans hu.symm) _).trans (ev _).symm

end TraceLift
end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
