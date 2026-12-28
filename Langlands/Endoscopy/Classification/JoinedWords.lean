import Langlands.Endoscopy.Classification.JoinedPresentation
import Langlands.Endoscopy.Classification.NormalizerGroup

/-! # Words for induction in stages before passing to component classes -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Presentation
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {q : B.Presentation x} {n : B.Presentation q.residual} (h : q.Aligned n)

private def sumPerm {a b : ℕ} (v : Equiv.Perm (Fin a)) (w : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a+b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr v w).trans finSumFinEquiv)

private theorem left {a b : ℕ} (v : Equiv.Perm (Fin a)) (w : Equiv.Perm (Fin b)) (j : Fin a) :
    sumPerm v w (Fin.castAdd b j) = Fin.castAdd b (v j) := by simp [sumPerm]

private theorem right {a b : ℕ} (v : Equiv.Perm (Fin a)) (w : Equiv.Perm (Fin b)) (j : Fin b) :
    sumPerm v w (Fin.natAdd a j) = Fin.natAdd a (w j) := by simp [sumPerm]

def joinWeyl (v : n.Weyl) (w : q.Weyl) : (joined h).Weyl where
  flip := Fin.append v.flip w.flip
  perm := sumPerm v.perm w.perm
  preserves j := by
    change Fin.append n.gl q.gl (sumPerm v.perm w.perm j) = Fin.append n.gl q.gl j
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
    cases a with
    | inl k => rw [finSumFinEquiv_apply_left,left,Fin.append_left,Fin.append_left,v.preserves]
    | inr k => rw [finSumFinEquiv_apply_right,right,Fin.append_right,Fin.append_right,w.preserves]

private theorem inv_left {a b : ℕ} (v : Equiv.Perm (Fin a)) (w : Equiv.Perm (Fin b)) (j : Fin a) :
    (sumPerm v w)⁻¹ (Fin.castAdd b j) = Fin.castAdd b (v⁻¹ j) := by
  apply (sumPerm v w).injective
  rw [left]
  simp

private theorem inv_right {a b : ℕ} (v : Equiv.Perm (Fin a)) (w : Equiv.Perm (Fin b)) (j : Fin b) :
    (sumPerm v w)⁻¹ (Fin.natAdd a j) = Fin.natAdd a (w⁻¹ j) := by
  apply (sumPerm v w).injective
  rw [right]
  simp

theorem joinWeyl_mul (v v' : n.Weyl) (w w' : q.Weyl) :
    joinWeyl h (v*v') (w*w') = joinWeyl h v w * joinWeyl h v' w' := by
  refine Weyl.ext ?_ ?_
  · change Fin.append (v*v').flip (w*w').flip = Fin.append v.flip w.flip +
      (Fin.append v'.flip w'.flip) ∘ ⇑(sumPerm v.perm w.perm)⁻¹
    funext j
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := n.t) (n := q.t)).surjective j
    cases a <;> simp only [Weyl.mul_flip,Pi.add_apply,Function.comp_apply,
      finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,inv_left,inv_right,
      Fin.append_left,Fin.append_right]
  change sumPerm (v.perm*v'.perm) (w.perm*w'.perm) =
    sumPerm v.perm w.perm * sumPerm v'.perm w'.perm
  apply Equiv.ext
  intro j
  obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := n.t) (n := q.t)).surjective j
  cases a <;> simp only [Equiv.Perm.mul_apply,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,left,right]

def joinWord (z : n.Word) (w : q.Weyl) : (joined h).Word := ⟨joinWeyl h z.toWeyl w,z.s₀⟩

theorem joinWord_product (z : n.Word) (w : q.Weyl) :
    (joined h).word (joinWord h z w) =
      (joined h).word (joinWord h z 1) * (joined h).word (joinWord h ⟨1,0⟩ w) := by
  refine Prod.ext ?_ ?_
  · simp [word,joinWord]
    exact map_zero (B.P n.residual).family.centralRelations.mkQ
  change joinWeyl h z.toWeyl w = joinWeyl h z.toWeyl 1 * joinWeyl h 1 w
  rw [← joinWeyl_mul,mul_one,one_mul]

theorem joined_pad (s : A (B.P n.residual).I) :
    pad (joined h).keep s = pad q.keep (pad n.keep s) := by
  change _ = pad q.keep (∑ j, s j • e (n.keep j))
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,pad_e]; rfl

/-- Equality of representatives, including the choice of the first of the two
places of a flipped good block. -/
theorem component_joinWord (z : n.Word) (w : q.Weyl) :
    (joined h).component (joinWord h z w) = q.component ⟨w,n.component z⟩ := by
  have hi (j : n.NewPositions) :
      (joinWord h z w).flip (joinPositions h (.inl j)).val = z.flip j.val :=
    Fin.append_left z.flip w.flip j.val
  have ho (j : q.NewPositions) :
      (joinWord h z w).flip (joinPositions h (.inr j)).val = w.flip j.val :=
    Fin.append_right z.flip w.flip j.val
  let F (j : q.JoinedPositions n) :=
    (joinWord h z w).flip j.val • e ((joined h).places (.inr (j,false)))
  change pad (joined h).keep z.s₀ + ∑ j, F j =
    pad q.keep (pad n.keep z.s₀ + ∑ j : n.NewPositions, z.flip j.val • e (n.places (.inr (j,false)))) +
      ∑ j : q.NewPositions, w.flip j.val • e (q.places (.inr (j,false)))
  rw [← Equiv.sum_comp (joinPositions h) F,Fintype.sum_sum_type,joined_pad]
  simp only [F,hi,ho,joined_inner,joined_outer,map_add,map_sum,map_smul,pad_e,add_assoc]

theorem component_inner (z : n.Word) :
    (joined h).component (joinWord h z 1) = pad q.keep (n.component z) := by
  rw [component_joinWord]
  simp [component]

theorem component_outer (w : q.Weyl) :
    (joined h).component (joinWord h ⟨1,0⟩ w) = q.component ⟨w,0⟩ := by
  rw [component_joinWord]
  simp [component]

end Langlands.Endoscopy.Classification.PacketTable.Presentation
