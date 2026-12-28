import Langlands.Endoscopy.Classification.ResidualMarking
import Langlands.Endoscopy.Classification.KernelDescent
import Langlands.Endoscopy.Classification.ComponentInductionProof

/-! # Detecting individual reflections in the full component group -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x}

namespace Presentation

/-- The GL factors give distinct new good types, each with two new places. -/
structure FreshBlocks (p : B.Presentation x) : Prop where
  good : ∀ j, B.C.goodType (B.P x).group (p.gl j)
  distinct : Function.Injective p.gl
  newType : ∀ j k, p.gl j ≠ (B.P p.residual).block k

namespace FreshBlocks
variable (h : p.FreshBlocks)

private def weight (p : B.Presentation x) (j : Fin p.t) : A (B.P x).I →ₗ[ZMod 2] ZMod 2 where
  toFun s := ∑ k, if (B.P x).block k = p.gl j then s k else 0
  map_add' s t := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp
  map_smul' a s := by
    simp only [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp

private theorem weight_e (p : B.Presentation x) (j : Fin p.t) (k : (B.P x).I) :
    weight p j (e k) = if (B.P x).block k = p.gl j then 1 else 0 := by
  change (∑ i, if (B.P x).block i = p.gl j then e k i else 0) = _
  rw [Finset.sum_eq_single k]
  · simp [e]
  · intro i _ hi
    simp [e,hi]
  · simp

include h in
private theorem center (j : Fin p.t) : weight p j (z _) = 0 := by
  change (∑ k, if (B.P x).block k = p.gl j then (1 : ZMod 2) else 0) = 0
  rw [← Equiv.sum_comp p.places, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have ha (k) : (B.P p.residual).block k ≠ p.gl j := (h.newType j k).symm
  simp only [p.keeps,ha, ↓reduceIte,Finset.sum_const_zero,zero_add,Fintype.sum_bool,p.inserts]
  exact Finset.sum_eq_zero fun _ _ => CharTwo.add_self_eq_zero _

/-- Sum the coordinates of the two places of a given new type. -/
def detect (h : p.FreshBlocks) (j : Fin p.t) : (B.P x).family.Full →ₗ[ZMod 2] ZMod 2 :=
  (B.P x).family.centralRelations.liftQ (weight p j)
    ((B.P x).family.descends _ (by
      intro k m he
      change (B.P x).block k = (B.P x).block m at he
      rw [weight_e,weight_e,he]) (h.center j))

theorem detect_gen (j : Fin p.t) (k : (B.P x).I) :
    h.detect j ((B.P x).family.gen k) = if (B.P x).block k = p.gl j then 1 else 0 :=
  weight_e p j k

theorem detect_residual (j : Fin p.t) (b : (B.P p.residual).family.Full) :
    h.detect j (p.blockInclusion.inclusion b) = 0 := by
  obtain ⟨s,rfl⟩ := (B.P p.residual).family.centralRelations.mkQ_surjective b
  rw [p.blockInclusion.inclusion_mkQ]
  change weight p j (∑ k, s k • e (p.places (.inl k))) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul,weight_e,p.keeps,ite_eq_right (h.newType j k).symm,smul_zero]

theorem detect_flip (j : Fin p.t) (w : p.Weyl) : h.detect j (p.flipPart w) = w.flip j := by
  rw [flipPart,map_sum,Finset.sum_eq_single ⟨j,h.good j⟩]
  · rw [map_smul,detect_gen,p.inserts,ite_eq_left rfl]
    exact mul_one _
  · intro k _ hk
    have ne : p.gl k.val ≠ p.gl j := fun he => hk (Subtype.ext (h.distinct he))
    rw [map_smul,detect_gen,p.inserts,ite_eq_right ne,smul_zero]
  · simp

theorem detect_word (j : Fin p.t) (n : p.Normalizer) :
    h.detect j (p.componentHom n).toAdd = n.2.flip j := by
  rw [componentHom,MonoidHom.coprod_apply]
  change h.detect j (p.blockInclusion.inclusion n.1.toAdd + p.flipPart n.2) = _
  rw [map_add,detect_residual,zero_add,detect_flip]

include h in
theorem injective : Function.Injective p.componentHom := by
  rintro ⟨a,v⟩ ⟨b,w⟩ he
  have hw : v = w := by
    apply Weyl.ext
    · funext j
      exact (h.detect_word j (a,v)).symm.trans ((congrArg (fun x => h.detect j x.toAdd) he).trans
        (h.detect_word j (b,w)))
    apply Equiv.ext
    intro j
    exact h.distinct ((v.preserves j).trans (w.preserves j).symm)
  subst w
  rw [componentHom,MonoidHom.coprod_apply,MonoidHom.coprod_apply] at he
  have hab := congrArg Multiplicative.toAdd (mul_right_cancel he)
  exact Prod.ext (congrArg Multiplicative.ofAdd (p.blockInclusion.injective hab)) rfl

end FreshBlocks

/-- All three restrictions are necessary, even after dividing by the centre. -/
theorem componentHom_bijective_iff (p : B.Presentation x) :
    Function.Bijective p.componentHom ↔ p.FreshBlocks := by
  refine ⟨fun h => ?_,fun h => ⟨h.injective,p.componentHom_surjective⟩⟩
  have good (j : Fin p.t) : B.C.goodType (B.P x).group (p.gl j) := by
    by_contra hn
    have he := h.1 ((p.componentHom_refl_bad j hn).trans (map_one _).symm)
    have e : (Pi.single j 1 : Fin p.t → ZMod 2) j = 0 := congrArg (fun n : p.Normalizer => n.2.flip j) he
    simp at e
  refine ⟨good,?_,?_⟩
  · intro j k hgl
    have he : p.reflGen j = p.reflGen k := by
      apply h.1
      rw [p.componentHom_refl_good j (good j),p.componentHom_refl_good k (good k)]
      exact congrArg Multiplicative.ofAdd (p.gen_place hgl false false)
    by_contra hn
    have e : (Pi.single j 1 : Fin p.t → ZMod 2) j = (Pi.single k 1 : Fin p.t → ZMod 2) j :=
      congrArg (fun n : p.Normalizer => n.2.flip j) he
    simp [hn] at e
  intro j k he
  have hr : p.reflGen j = p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.gen k)) := by
    apply h.1
    rw [p.componentHom_refl_good j (good j),p.componentHom_residual]
    apply congrArg Multiplicative.ofAdd
    change _ = p.blockInclusion.inclusion ((B.P p.residual).family.gen k)
    rw [p.blockInclusion.inclusion_gen]
    apply GoodFamily.gen_eq
    exact (p.inserts ⟨j,good j⟩ false).trans (he.trans (p.keeps k).symm)
  have e : (Pi.single j 1 : Fin p.t → ZMod 2) j = 0 := congrArg (fun n : p.Normalizer => n.2.flip j) hr
  simp at e

theorem freshBlocks_of_one (ht : p.t = 1) (hn : ¬ (p.proper (ht.symm ▸ Nat.one_pos)).Covered) :
    p.FreshBlocks := by
  have uniq (j k : Fin p.t) : j = k := Fin.ext (by omega)
  unfold ProperInduction.Covered at hn
  push Not at hn
  obtain ⟨j,hg,hnew⟩ := hn
  exact ⟨fun i => uniq j i ▸ hg,fun {i k} _ => uniq i k,fun i => uniq j i ▸ hnew⟩

end Presentation

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}

theorem ActionLaws.descent_of_fresh (laws : R.ActionLaws p) (h : p.FreshBlocks) : R.Descent p := by
  apply laws.descent
  intro U hu _ z w hz hw
  exact R.value_eq_of_word p (h.injective (hz.trans (by rw [hw,map_one]))) _

/-- This computation uses the model at the selected presentation only. -/
theorem Models.shifted_value {M : R.ActionAt p} (h : R.Models p M) (z : p.Word)
    (f : B.S.Test (B.P x).group) : M.value (p.component z + (B.P x).sArthur) f = R.value p z f := by
  have hs : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  unfold ComponentAction.value value
  rw [add_assoc,hs,add_zero]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [h j z]

theorem ActionLaws.marking_of_fresh (laws : R.ActionLaws p) (h : p.FreshBlocks) (L : R.Lists p) :
    ∃ (M : R.ActionAt p) (d : M.Marking), R.Models p M ∧ d.Restricts ∧
      ∀ (z : p.Word) f, B.S.distribution (B.P x) d.packet (p.component z + (B.P x).sArthur) f =
        R.value p z f := by
  obtain ⟨M,hm⟩ := (laws.descent_of_fresh h).models L
  obtain ⟨d⟩ := M.marking
  exact ⟨M,d,hm,d.restricts,fun z f => (d.distribution _ f).trans (hm.shifted_value z f)⟩

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
