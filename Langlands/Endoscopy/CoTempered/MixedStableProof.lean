import Langlands.Endoscopy.CoTempered.MixedStable

/-! # Construction of the transfer graph from principal test pairs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank Packet
open scoped Classical
universe t v k i g r o a w b
namespace MixedStable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {F : Module.End ℕ (TableIrr B →₀ ℕ)} {J : Module.End ℂ W}
    (A : Tests.{t,v,k,i,g,r,o,w,b} B F J)

local notation "τ" => change A.δ

private structure Graph (v : TableIrr B →₀ ℂ) (w : W) : Prop where
  supp : ∀ p, ¬ A.scope p.1 → v p = 0
  fixed : v.mapDomain τ = v
  mem : w ∈ A.grades
  pair : ∀ j, ordinary B (A.group j) (A.test j) v = A.right j w

private theorem twice (p : TableIrr B) : τ (τ p) = p := by
  rcases p with ⟨H,π⟩
  exact congrArg (Sigma.mk H) ((A.δ H).involutive π)

private theorem twist (v : TableIrr B →₀ ℂ) :
    complexEnd F (v.mapDomain τ) = (complexEnd F v).mapDomain τ := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, hx, hy, map_add, Finsupp.mapDomain_add]
  | single p z =>
    rw [Finsupp.mapDomain_single, complexEnd, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Finsupp.mapDomain_smul]
    congr 1
    ext q
    obtain ⟨q,rfl⟩ := (show Function.Involutive τ from twice A).surjective q
    rw [Finsupp.mapDomain_apply_of_injective (show Function.Involutive τ from twice A).injective]
    simp [toComplex,A.comm]

private theorem expand (v : TableIrr B →₀ ℂ) :
    v = ∑ p ∈ v.support, v p • Finsupp.single p 1 := by
  simp only [Finsupp.smul_single_one]
  exact (Finsupp.sum_single v).symm

private theorem lower {v : TableIrr B →₀ ℂ} {w : W} (h : Graph A v w) :
    Graph A (complexEnd F v) (J w) where
  supp := by
    intro q hq
    rw [expand v, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have ha : A.scope p.1 := by_contra fun hn => (Finsupp.mem_support_iff.mp hp) (h.supp p hn)
    have hz : F (Finsupp.single p 1) q = 0 := by_contra fun ne => hq (A.closed p q ha ne)
    simp [complexEnd,toComplex,hz]
  fixed := by rw [← twist, h.fixed]
  mem := A.lower _ h.mem
  pair := by
    intro j
    obtain ⟨n,l,c,left,right⟩ := A.descent j v.support {w}
    rw [right w (Finset.mem_singleton_self _) h.mem]
    simp only [← h.pair]
    rw [expand v]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have ha : A.scope p.1 := by_contra fun hn => (Finsupp.mem_support_iff.mp hp) (h.supp p hn)
    rw [left p hp ha,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

private theorem detects {v : TableIrr B →₀ ℂ} (h : Graph A v 0) : v = 0 := by
  ext ⟨H,π⟩
  by_cases ha : A.scope H
  · let u := Finsupp.lcomapDomain (R := ℂ) (tableFiber B H) (tableFiber B H).injective v
    have hu : u.mapDomain (A.δ H).twist = u := by
      ext x
      obtain ⟨x,rfl⟩ := (A.δ H).twist.surjective x
      rw [Finsupp.mapDomain_apply_of_injective (A.δ H).twist.injective]
      have he := Finsupp.mapDomain_apply_of_injective
        (show Function.Involutive τ from twice A).injective v ⟨H,x⟩
      rw [h.fixed] at he
      exact he.symm
    have hz (k : B.S.ConnectedTest H) : B.S.realize H u k.val = 0 := by
      obtain ⟨j,hj⟩ := A.cover H ha k
      have eq := h.pair j
      rw [hj, map_zero] at eq
      change ((B.C.kind H).index : ℂ)⁻¹ * B.S.realize H u k.val = 0 at eq
      apply (mul_eq_zero.mp eq).resolve_left
      cases B.C.kind H <;> norm_num [Kind.index]
    have eq : u = 0 := by
      apply B.S.realize_injective (A.independent H ha)
      rw [map_zero]
      funext f
      obtain ⟨f₀,f₁,h₀,h₁,add⟩ := (A.split H ha).split 0 f
      have hconn : ∀ z, ¬ B.S.inIdentity H z → f₀.val z = 0 := by
        intro z hn
        exact h₀ z (by rw [Spectrum.component,ite_eq_right hn]; decide)
      have ho := (A.δ H).realize_twist u h₁
      rw [hu] at ho
      simp [parityCharacter] at ho
      have hzero : B.S.realize H u f₁ = 0 := by
        apply (mul_eq_zero.mp (show (2 : ℂ) * B.S.realize H u f₁ = 0 by
          rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp ho)).resolve_left
        norm_num
      rw [B.S.realize_add_test add, hz ⟨f₀,hconn⟩,hzero,add_zero]
      rfl
    exact DFunLike.congr_fun eq π
  · exact h.supp ⟨H,π⟩ ha

private theorem outside (x : Key K) (p : TableIrr B) (hne : p.1 ≠ (B.P x).group) :
    packet (tableFiber B (B.P x).group) (B.packet x) p = 0 := by
  rw [packet,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne ?_
  exact fun e => hne (congrArg Sigma.fst e)

private theorem atKey (x : Key K) (ha : (B.P x).sArthur = 0) (H : B.C.G)
    (h : B.S.ConnectedTest H) (e : H = (B.P x).group) :
    ordinary B H h (packet (tableFiber B (B.P x).group) (B.packet x)) =
      B.S.connectedValue (B.P x) (B.packet x) (e ▸ h) := by
  subst H
  change _ * B.S.realize _ (Finsupp.lcomapDomain _ _ _) h.val = _
  rw [project_packet, Spectrum.connectedValue, Spectrum.distribution,ha]
  simp only [Packet.PairedPacket.packetVector, map_sum, Finset.sum_apply, zero_add, map_zero,
    AddChar.map_zero_eq_one, one_smul, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (B.S.realize_single ((B.packet x).label j) 1 h.val).trans (one_mul _)

private theorem endpoint {D : B.Transfers.{t,v,k,i,g,r,o,a}} {x : Key K} {w : W}
    (T : Endpoint A D x w) :
    Graph A (packet (tableFiber B (B.P x).group) (B.packet x)) w where
  supp := fun p hp => outside x p (fun e => hp (e.symm ▸ T.allowed))
  fixed := by
    obtain ⟨a⟩ := T.action
    rw [packet,Finsupp.mapDomain_finsetSum]
    refine Eq.trans ?_ (Equiv.sum_comp a.perm (fun j =>
      Finsupp.single (tableFiber B (B.P x).group ((B.packet x).label j)) (1 : ℂ)))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.mapDomain_single,a.label]
    rfl
  mem := T.inside
  pair := by
    intro j
    by_cases e : A.group j = (B.P x).group
    · obtain ⟨f,hm,hf⟩ := T.source j e
      rw [hf,atKey x T.arthur _ _ e,T.ecr f _ hm]
    · have hz : Finsupp.lcomapDomain (R := ℂ) (tableFiber B (A.group j))
          (tableFiber B (A.group j)).injective
          (packet (tableFiber B (B.P x).group) (B.packet x)) = 0 := by
        ext π
        exact outside x ⟨A.group j,π⟩ e
      simp only [ordinary,LinearMap.smul_apply,LinearMap.comp_apply,hz,map_zero,smul_zero,
        T.outside j e]

private def space : Submodule ℂ (TableIrr B →₀ ℂ) where
  carrier := {v | ∃ w, Graph A v w}
  zero_mem' := ⟨0,fun _ _ => rfl,by simp,A.grades.zero_mem,fun _ => by simp⟩
  add_mem' := by
    rintro v v' ⟨w,h⟩ ⟨w',h'⟩
    exact ⟨w+w',fun p hp => by simp [h.supp p hp,h'.supp p hp],
      by rw [Finsupp.mapDomain_add,h.fixed,h'.fixed],A.grades.add_mem h.mem h'.mem,
      fun j => by rw [map_add,map_add,h.pair,h'.pair]⟩
  smul_mem' := by
    rintro z v ⟨w,h⟩
    exact ⟨z • w,fun p hp => by simp [Finsupp.smul_apply,h.supp p hp],
      by rw [Finsupp.mapDomain_smul,h.fixed],A.grades.smul_mem z h.mem,
      fun j => by rw [map_smul,map_smul,h.pair]⟩

private theorem unique {w w' : W} (h : w ∈ A.grades) (h' : w' ∈ A.grades)
    (e : ∀ j, A.right j w = A.right j w') : w = w' := by
  apply sub_eq_zero.mp
  exact A.total _ (A.grades.sub_mem h h') (fun j => by rw [map_sub,e,sub_self])

private theorem construct :
    ∃ (hs : ∀ v ∈ space A, complexEnd F v ∈ space A) (M : space A →ₗ[ℂ] W),
      Function.Injective M ∧ (∀ v, M ((complexEnd F).restrict hs v) = J (M v)) ∧
      ∀ v : space A, ∀ w, Graph A v w → M v = w := by
  have hs : ∀ v ∈ space A, complexEnd F v ∈ space A := by
    rintro v ⟨w,h⟩
    exact ⟨J w,lower A h⟩
  choose m hm using (show ∀ v : space A, ∃ w, Graph A v.val w from fun v => v.property)
  let M : space A →ₗ[ℂ] W := {
    toFun := m
    map_add' := fun x y => unique A (hm _).mem (A.grades.add_mem (hm x).mem (hm y).mem)
      (fun j => by rw [← (hm _).pair,Submodule.coe_add,map_add,(hm x).pair,(hm y).pair,map_add])
    map_smul' := fun z x => unique A (hm _).mem (A.grades.smul_mem _ (hm x).mem)
      (fun j => by rw [← (hm _).pair,SetLike.val_smul,map_smul,(hm x).pair,map_smul]; rfl) }
  have eq (v : space A) (w : W) (h : Graph A v w) : M v = w :=
    unique A (hm v).mem h.mem fun j => ((hm v).pair j).symm.trans (h.pair j)
  refine ⟨hs,M,?_,fun v => eq _ _ (lower A (hm v)),eq⟩
  intro x y hy
  have h := hm (x-y)
  change m x = m y at hy
  have hz : m (x-y) = 0 := A.total _ h.mem (fun j => by
    rw [← h.pair,Submodule.coe_sub,map_sub,(hm x).pair,(hm y).pair,hy,sub_self])
  rw [hz] at h
  exact Subtype.ext (sub_eq_zero.mp (detects A h))

end MixedStable

theorem mixedStable : MixedStableStatement.{t,v,k,i,g,r,o,a,w,b} := by
  intro V grp top K B W add mod F J A
  obtain ⟨hs,M,inj,comm,eq⟩ := MixedStable.construct A
  refine ⟨_,hs,M,inj,comm,?_⟩
  intro D x w h
  have hw := MixedStable.endpoint A h
  exact ⟨⟨w,hw⟩,eq _ _ hw⟩

end Langlands.Endoscopy.CoTempered
