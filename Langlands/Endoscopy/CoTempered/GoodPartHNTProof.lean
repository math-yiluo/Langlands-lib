import Langlands.Endoscopy.CoTempered.GoodPartHNT
import Langlands.Endoscopy.CoTempered.GoodPartSquareProof
import Langlands.Endoscopy.CoTempered.GoodPartAubertProof

/-! # Selection of the residual class and identification of the marked HNT summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a l t

private theorem find_larger {G ι κ : Type*} [Fintype ι] [Fintype κ] {A : ι → G}
    {C : κ → G} (h : (∑ s, Finsupp.single (A s) (1 : ℂ)) = ∑ r, Finsupp.single (C r) 1)
    (s : ι) : ∃ r, A s = C r := by
  have hn := summand_ne A s
  rw [h, Finsupp.finsetSum_apply] at hn
  obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨r,by by_contra he; simp [Ne.symm he] at hr⟩

set_option maxHeartbeats 800000 in
theorem goodPartHNT : GoodPartHNTStatement.{u,v,w,i,g,r,o,a,l,t} := by
  intro W _ _ K B D R x y p q N M hp hq Λ S ρ a b hn hm j k m P K₀ K₁ τ₀ τ₁ h₀ h₁
    z z' d hd hstd htem f V hf hbr hv T H ι _ L ht hh hl hsq A he ha hstep
  obtain ⟨i,hi⟩ := hsq.lift ht (hh _ hd)
  let c := L i
  have hfree : (B.packet z).MultiplicityFree := fun _ _ h => htem.2.1.injective (Subtype.ext h)
  obtain ⟨hcoef,hres⟩ := (branching_source hbr hfree hv d).2 c hi
  have hmatch : SamePairing B z z' d c := by
    intro l r h
    have h' := hres ((B.P z').family.gen r)
    rw [hf l r h] at h'
    exact h'
  let k₁ : q.Class := ⟨(B.packet q.residual).label k, k, rfl⟩
  have hd' : S.HNTTempered ρ a b τ₁ ((B.packet z').label c) := hl i
  have hsub := (hm.tadic k₁ m K₁ τ₁ h₁ (B.group z') ((B.packet z').label c) hd'.1).2 hd'
  let s := hsub.choose
  have hs := hsub.choose_spec
  -- The smaller Tadić criterion gives a summand with this particular residual class.
  have hsmall := hm.ag (M.label _ s) (m.hnt ρ a b) (B.group z') ((B.packet z').label c)
    (h₁.1.hnt ρ a b) (hl i).1 hs
  have hlarge := hstep s c _ hi hsmall
  have heq : (m.hnt ρ a b) + P = (m + P).hnt ρ a b := by
    simp only [HalfMultisegment.hnt, add_right_comm m _ P]
  -- On the larger induction the same standard module singles out the original mark.
  have hex := find_larger he s
  let r := hex.choose
  have hr : A s = N.label _ r := hex.choose_spec
  rw [heq,hr] at hlarge
  have hu := (hn.tadic ((B.packet p.residual).toSupport j.1) (m + P) K₀ τ₀ h₀
    (B.group z) ((B.packet z).label d) hd.1).1
    r j.2 (hn.sub (N.label _ r) ((m + P).hnt ρ a b) (B.group z) ((B.packet z).label d) hlarge)
    (hn.sub (N.label _ j.2) ((m + P).hnt ρ a b) (B.group z) ((B.packet z).label d) hstd)
  have hj := hr.trans (congrArg (N.label ((B.packet p.residual).label j.1)) hu)
  have hpair := ha s j.2 hj
  let Z := hq.1.some ((B.packet q.residual).toSupport k)
  exact ⟨s,c,hj,hcoef,hl i,hsmall,⟨B.group z',(B.packet z').label c,hl i,hsmall⟩,hpair,hpair.restrict hp hq,hmatch,
    Z.inc s,Z.proj s,Function.LeftInverse.injective (Z.retract s),Z.retract s⟩

end Langlands.Endoscopy.CoTempered
