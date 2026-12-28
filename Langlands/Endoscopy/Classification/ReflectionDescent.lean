import Langlands.Endoscopy.Classification.KernelDescent
import Langlands.Endoscopy.Classification.ComponentInductionProof

/-! # Descent of a normalizer action from reflection relations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o a t
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace Presentation
variable (p : B.Presentation x)

/-- Lift a full representative using a sign change for an odd number of
selected places in each added pair. -/
def signedLift (s : A (B.P x).I) : p.Normalizer :=
  (Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ (project p.keep s)),
    ⟨fun j => if h : B.C.goodType (B.P x).group (p.gl j) then
        s (p.places (.inr (⟨j,h⟩,false))) + s (p.places (.inr (⟨j,h⟩,true)))
      else 0, 1, fun _ => rfl⟩)

theorem signedLift_add (s t : A (B.P x).I) :
    p.signedLift (s+t) = p.signedLift s * p.signedLift t := by
  apply Prod.ext
  · simp [signedLift]
  refine Weyl.ext ?_ (by simp [signedLift])
  funext j
  simp [signedLift]
  split <;> simp [add_add_add_comm]

theorem signedLift_zero : p.signedLift 0 = 1 := by
  have e := p.signedLift_add 0 0
  rw [add_zero] at e
  exact (mul_left_cancel (show p.signedLift 0 * p.signedLift 0 = p.signedLift 0 * 1 by
    rw [← e,mul_one]))

theorem signedLift_center : p.signedLift (z _) = 1 := by
  refine Prod.ext ?_ (Weyl.ext ?_ rfl)
  · change Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ (z _)) = 1
    rw [GoodFamily.central_zero]
    rfl
  funext j
  change (p.signedLift (z _)).2.flip j = 0
  simp [signedLift,z,CharTwo.add_self_eq_zero]

theorem signedLift_pad (s : A (B.P p.residual).I) :
    p.signedLift (pad p.keep s) =
      p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ s)) := by
  refine Prod.ext ?_ (Weyl.ext ?_ rfl)
  · change Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ
      (project p.keep (pad p.keep s))) = _
    rw [project_pad]
    rfl
  funext j
  change (p.signedLift (pad p.keep s)).2.flip j = 0
  have zero (k) : pad p.keep s (p.places (.inr k)) = 0 := by
    change (∑ i, s i • e (p.places (.inl i))) (p.places (.inr k)) = 0
    simp [Finset.sum_apply,e]
  simp [signedLift,zero]

theorem signedLift_keep (k : (B.P p.residual).I) :
    p.signedLift (e (p.places (.inl k))) =
      p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.gen k)) := by
  exact (congrArg p.signedLift (pad_e p.keep k).symm).trans (p.signedLift_pad _)

theorem signedLift_pair (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (b : Bool) :
    p.signedLift (e (p.places (.inr (j,b)))) = p.reflGen j.val := by
  refine Prod.ext ?_ (Weyl.ext ?_ rfl)
  · have hm : p.places (.inr (j,b)) ∉ Set.range p.keep := by
      rintro ⟨k,h⟩
      exact Sum.inl_ne_inr (p.places.injective h)
    simp [signedLift,project_missing p.keep hm,reflGen]
  funext k
  by_cases hk : k = j.val
  · subst k
    cases b <;> simp [signedLift,reflGen,j.property,e]
  have hn (h : B.C.goodType (B.P x).group (p.gl k)) :
      (⟨k,h⟩ : {i // B.C.goodType (B.P x).group (p.gl i)}) ≠ j := fun e => hk (congrArg Subtype.val e)
  simp [signedLift,reflGen,e,hk,hn]

variable {H : Type t} [Monoid H]

/-- Generator identities on the actual normalizer action. -/
structure ReflectionRelations (ρ : p.Normalizer →* H) : Prop where
  permutation : ∀ σ, ρ (p.permGen σ) = 1
  bad : ∀ j, ¬ B.C.goodType (B.P x).group (p.gl j) → ρ (p.reflGen j) = 1
  repeated : ∀ j k, p.gl j = p.gl k → ρ (p.reflGen j) = ρ (p.reflGen k)
  retained : ∀ j, B.C.goodType (B.P x).group (p.gl j) → ∀ k,
    p.gl j = (B.P p.residual).block k →
    ρ (p.reflGen j) = ρ (p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.gen k)))

namespace ReflectionRelations
variable {p} {ρ : p.Normalizer →* H} (h : p.ReflectionRelations ρ)
include h

private theorem iso (j k : (B.P x).I) (he : (B.P x).block j = (B.P x).block k) :
    ρ (p.signedLift (e j)) = ρ (p.signedLift (e k)) := by
  obtain ⟨j,rfl⟩ := p.places.surjective j
  obtain ⟨k,rfl⟩ := p.places.surjective k
  rcases j with j|⟨j,b⟩ <;> rcases k with k|⟨k,c⟩ <;>
    simp only [p.keeps,p.inserts] at he <;> simp only [signedLift_keep,signedLift_pair]
  · rw [(B.P p.residual).family.gen_eq he]
  · exact (h.retained k.val k.property j he.symm).symm
  · exact h.retained j.val j.property k he
  · exact h.repeated j.val k.val he

private theorem kills (s : A (B.P x).I) (hs : s ∈ (B.P x).family.centralRelations) :
    ρ (p.signedLift s) = 1 := by
  let U : Submodule (ZMod 2) (A (B.P x).I) := {
    carrier := {t | ρ (p.signedLift t) = 1}
    zero_mem' := by simp [signedLift_zero]
    add_mem' := by
      intro a b ha hb
      exact (congrArg ρ (p.signedLift_add a b)).trans
        ((map_mul _ _ _).trans (by rw [ha,hb,one_mul]))
    smul_mem' := by
      intro c t ht
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) c with rfl|rfl
      · simp [signedLift_zero]
      · rwa [one_smul] }
  have le : (B.P x).family.centralRelations ≤ U := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,k,he,rfl⟩
      change ρ (p.signedLift (e j + e k)) = 1
      have self : e k + e k = 0 := by funext i; exact CharTwo.add_self_eq_zero _
      rw [signedLift_add,map_mul,h.iso j k he,← map_mul,← signedLift_add,self,signedLift_zero,map_one]
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = z _)
    change ρ (p.signedLift (z _)) = 1
    rw [signedLift_center,map_one]
  exact le hs

private theorem represents (n : p.Normalizer) : ∃ s,
    p.componentHom n = Multiplicative.ofAdd ((B.P x).family.centralRelations.mkQ s) ∧
      ρ n = ρ (p.signedLift s) := by
  have hn : n ∈ Submonoid.closure (Set.range p.residualGen ∪ Set.range p.permGen ∪
      Set.range p.reflGen) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, p.closure_generators]
    exact Subgroup.mem_top _
  refine Submonoid.closure_induction (motive := fun m _ => ∃ s,
    p.componentHom m = Multiplicative.ofAdd ((B.P x).family.centralRelations.mkQ s) ∧
      ρ m = ρ (p.signedLift s)) ?_ ⟨0,by simp,by rw [signedLift_zero]⟩ ?_ hn
  · rintro _ ((⟨b,rfl⟩ | ⟨σ,rfl⟩) | ⟨j,rfl⟩)
    · obtain ⟨s,hs⟩ := (B.P p.residual).family.centralRelations.mkQ_surjective b.toAdd
      refine ⟨pad p.keep s,?_,?_⟩
      · rw [p.componentHom_residual,← hs,p.blockInclusion.inclusion_mkQ]
      · rw [p.signedLift_pad,hs]; rfl
    · exact ⟨0,by rw [p.componentHom_perm,map_zero]; rfl,by rw [h.permutation,signedLift_zero,map_one]⟩
    by_cases good : B.C.goodType (B.P x).group (p.gl j)
    · exact ⟨e (p.places (.inr (⟨j,good⟩,false))),p.componentHom_refl_good j good,
        by rw [p.signedLift_pair]⟩
    exact ⟨0,by rw [p.componentHom_refl_bad j good,map_zero]; rfl,
      by rw [h.bad j good,signedLift_zero,map_one]⟩
  rintro a b _ _ ⟨s,hs,es⟩ ⟨t,ht,et⟩
  exact ⟨s+t,by rw [map_mul,hs,ht,map_add]; rfl,by rw [map_mul,es,et,signedLift_add,map_mul]⟩

theorem kernel (n : p.Normalizer) (hn : p.componentHom n = 1) : ρ n = 1 := by
  obtain ⟨s,he,hv⟩ := h.represents n
  rw [he,ofAdd_eq_one,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hn
  exact hv.trans (h.kills s hn)

end ReflectionRelations

theorem reflectionRelations_iff (ρ : p.Normalizer →* H) :
    p.ReflectionRelations ρ ↔ ∀ n, p.componentHom n = 1 → ρ n = 1 := by
  refine ⟨ReflectionRelations.kernel,fun h => ?_⟩
  have same (n m) (e : p.componentHom n = p.componentHom m) : ρ n = ρ m := by
    have he := h (n*m⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
    have hm := map_mul ρ (n*m⁻¹) m
    rwa [inv_mul_cancel_right,he,one_mul] at hm
  refine ⟨fun σ => h _ (p.componentHom_perm σ),fun j hj => h _ (p.componentHom_refl_bad j hj),?_,?_⟩
  · intro j k he
    apply same
    by_cases hj : B.C.goodType (B.P x).group (p.gl j)
    · have hk : B.C.goodType (B.P x).group (p.gl k) := he ▸ hj
      rw [p.componentHom_refl_good j hj,p.componentHom_refl_good k hk]
      exact congrArg Multiplicative.ofAdd (p.gen_place he false false)
    have hk : ¬ B.C.goodType (B.P x).group (p.gl k) := he ▸ hj
    rw [p.componentHom_refl_bad j hj,p.componentHom_refl_bad k hk]
  intro j hj k he
  apply same
  rw [p.componentHom_refl_good j hj,p.componentHom_residual]
  apply congrArg Multiplicative.ofAdd
  change _ = p.blockInclusion.inclusion ((B.P p.residual).family.gen k)
  rw [p.blockInclusion.inclusion_gen]
  apply GoodFamily.gen_eq
  exact (p.inserts ⟨j,hj⟩ false).trans (he.trans (p.keeps k).symm)

/-- The lift has the prescribed component even when the new slots repeat
retained or other added blocks. -/
theorem componentHom_signedLift (s : A (B.P x).I) :
    p.componentHom (p.signedLift s) = Multiplicative.ofAdd ((B.P x).family.centralRelations.mkQ s) := by
  have he (k : (B.P x).I) :
      p.componentHom (p.signedLift (e k)) = Multiplicative.ofAdd ((B.P x).family.gen k) := by
    obtain ⟨k,rfl⟩ := p.places.surjective k
    rcases k with k|⟨j,b⟩
    · rw [signedLift_keep,componentHom_residual]
      exact congrArg Multiplicative.ofAdd (p.blockInclusion.inclusion_gen k)
    rw [signedLift_pair,p.componentHom_refl_good j.val j.property]
    exact congrArg Multiplicative.ofAdd (p.gen_place (j := j) (k := j) rfl false b)
  have hs : (∑ k, s k • e k) = s := by funext j; simp [Finset.sum_apply,e]
  rw [← hs]
  let P := fun v => p.componentHom (p.signedLift v) =
    Multiplicative.ofAdd ((B.P x).family.centralRelations.mkQ v)
  have hz : P 0 := by simp [P,signedLift_zero]
  have add (v w) (hv : P v) (hw : P w) : P (v+w) := by
    unfold P at *
    rw [signedLift_add,map_mul,hv,hw,map_add]
    rfl
  refine Finset.sum_induction _ P add hz ?_
  intro k _
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (s k) with e|e
  · rw [e,zero_smul]; exact hz
  · rw [e,one_smul]; exact he k

end Presentation

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- Test the relations on the paired operators before decomposing induction. -/
theorem ActionLaws.descent_of_reflections (laws : R.ActionLaws p)
    (h : ∀ c : p.Class, p.ReflectionRelations (action (laws.unit c) (laws.translates c).choose_spec.1
      (laws.translates c).choose_spec.2 (laws.extension c))) : R.Descent p :=
  ⟨laws.unit,laws.translates,laws.extension,fun c => (h c).kernel,laws.residual⟩

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
