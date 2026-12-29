import Langlands.Endoscopy.Classification.ProperPlacement
import Langlands.Endoscopy.Classification.SwapAlignment

/-! # Identifying the factor keys after removing one pair -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Parameter Parameter.LocalKind CoTempered CoTempered.PacketCoordinates
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

/-- Block and character properties needed to compare two given factors. -/
structure FactorCatalog (B : PacketTable.{u,v,w,i,g,r,o} K) : Prop where
  semisimple : SemisimpleParameters K
  presents : ∀ x, B.Presents x
  involutive : Function.Involutive B.C.dualConj
  fixed : ∀ x b, B.C.goodType (B.P x).group b → B.C.dualConj b = b
  parity : ∀ x y : Key K, x.G.SameFamily y.G → x.G.degree % 2 = y.G.degree % 2 →
    ∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P y).group b

namespace FactorCatalog
open private class_eq from Langlands.Endoscopy.Classification.SwapAlignment
open private PairRemoval.count_good from Langlands.Endoscopy.Classification.PairRemoval

theorem of_tensor {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.TensorCatalog ρ)
    (A : PacketCoordinates B) (ss : SemisimpleParameters K) (hp : ∀ x, B.Presents x) :
    B.FactorCatalog :=
  ⟨ss,hp,M.dual_involutive A,M.good_fixed A,(M.catalogConditions A).good⟩

private theorem index_eq {G H : Index (Quadratic W)} (hf : G.SameFamily H)
    (he : G.degree = H.degree) : G = H := by
  cases G <;> cases H <;> simp_all [Index.SameFamily,Index.degree]

variable (F : B.FactorCatalog)
include F

/-- The trace on the entire Arthur source determines the unchanged key. -/
theorem key_eq (hf : x.G.SameFamily y.G) (hb : (B.P x).blocks = (B.P y).blocks) : x = y := by
  have he := index_eq hf (by rw [← B.degree x,← B.degree y,hb])
  obtain ⟨G,h,ψ⟩ := x
  obtain ⟨H,h',φ⟩ := y
  change G = H at he
  subst H
  obtain ⟨ρ,hr,hρ⟩ := (F.presents ⟨G,h,ψ⟩).1
  obtain ⟨τ,ht,hτ⟩ := (F.presents ⟨G,h,φ⟩).1
  refine congrArg (fun a : G.Param => Key.mk G h a) (Subtype.ext ?_)
  change ψ.val = φ.val
  rw [← hr,← ht]
  apply class_eq (F.semisimple _ h ρ) (F.semisimple _ h τ)
  intro z
  rw [hρ,hτ,hb]

theorem dual_blocks (x : Key K) : (B.P x).blocks.map B.C.dualConj = (B.P x).blocks := by
  have hd : B.C.dualConj ∘ B.C.dualConj = id := funext F.involutive
  have hg : B.C.dualConj ∘ (B.P x).block = (B.P x).block :=
    funext fun j => F.fixed x _ ((B.P x).good j)
  simp only [ECR.Parameter.blocks,ECR.Catalog.expand,Multiset.map_add,
    Multiset.map_map,hd,hg,Multiset.map_id]
  ac_rfl

/-- A difference of two identical blocks forces self-duality even if no
compatibility rule for twisting and conjugate duality has been given. -/
theorem fixed_pair {b : B.C.Block} (hb : (B.P x).blocks = (B.P y).blocks + {b} + {b}) :
    B.C.dualConj b = b := by
  have h := F.dual_blocks x
  rw [hb,Multiset.map_add,Multiset.map_add,F.dual_blocks,Multiset.map_singleton,add_assoc,
    add_assoc] at h
  have hm : B.C.dualConj b ∈ ({b} + {b} : Multiset B.C.Block) := by
    rw [← add_left_cancel h]
    simp
  simpa using hm

/-- Construct a presentation with the *specified* residual key, including
all its retained occurrences. -/
theorem insert_pair (hf : x.G.SameFamily y.G) {b : B.C.Block}
    (hb : (B.P x).blocks = (B.P y).blocks + {b} + {b})
    (boundary : y.G = Index.splitEven 0 → B.C.dim b ≠ 1) :
    ∃ q : B.Presentation x, q.residual = y ∧ q.t = 1 ∧ ∀ j, q.gl j = b := by
  have hd : x.G.degree = y.G.degree + 2 * B.C.dim b := by
    rw [← B.degree x,← B.degree y,hb]
    simp [ECR.Catalog.dimension,two_mul,add_assoc,add_comm]
  have hg := F.parity x y hf (by omega)
  let J := (B.P y).I ⊕ ({_j : Fin 1 // B.C.goodType (B.P x).group b} × Bool)
  let f : J → B.C.Block := Sum.elim (B.P y).block (fun _ => b)
  have hc (c : B.C.Block) : Fintype.card {j // f j = c} = Fintype.card {j // (B.P x).block j = c} := by
    have hs {I : Type i} (a : I → B.C.Block) [Fintype I] :
        Fintype.card {j // a j = c} = ∑ j, if a j = c then 1 else 0 := by
      simp [Fintype.card_subtype]
    rw [hs,Fintype.sum_sum_type]
    change (∑ k, if (B.P y).block k = c then 1 else 0) +
      (∑ _ : {_j : Fin 1 // B.C.goodType (B.P x).group b} × Bool,
        if b = c then 1 else 0) = _
    rw [← hs (B.P y).block,PairRemoval.count_good,PairRemoval.count_good,← hg]
    by_cases e : c = b
    · subst c
      by_cases h : B.C.goodType (B.P x).group b <;>
        simp [h,hb,Multiset.count_add,Fintype.card_subtype,add_assoc]
    · simp [hb,Multiset.count_add,e,Ne.symm e]
  let a := fun c => Fintype.equivOfCardEq (hc c)
  have hdual := F.fixed_pair hb
  refine ⟨{ residual := y
            same := hf
            t := 1
            gl := fun _ => b
            selfDual := fun _ => hdual
            balance := by simpa using hd
            boundary := fun e _ => boundary e
            empty := fun e => (Nat.one_ne_zero e).elim
            blocks := by simp [hb,Finset.univ_unique,hdual]
            places := Equiv.ofFiberEquiv a
            keeps := fun k => Equiv.ofFiberEquiv_map a (.inl k)
            inserts := fun j t => Equiv.ofFiberEquiv_map a (.inr (j,t)) },rfl,rfl,fun _ => rfl⟩

end FactorCatalog

theorem Presentation.added_one {p : B.Presentation x} (ht : p.t = 1) (j : Fin p.t) :
    p.added = {p.gl j} + {p.gl j} := by
  have e : Finset.univ = ({j} : Finset (Fin p.t)) := by
    ext k
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Fin.ext (by omega)
  simp [added,e,p.selfDual]

namespace Side
variable {U V : Multiset B.C.Block} {H : B.Side x U} {L : B.Side y V}

/-- Compare the two *chosen* twists in the same family of groups. -/
structure Aligned (H : B.Side x U) (L : B.Side y V) : Prop where
  family : H.key.G.SameFamily L.key.G
  twist : H.factor.eta = L.factor.eta

theorem Aligned.unchanged (h : H.Aligned L) (F : B.FactorCatalog) (he : U = V) :
    L.key = H.key := by
  apply Eq.symm
  apply F.key_eq h.family
  rw [H.eq,L.eq,H.factor.twisted,L.factor.twisted,h.twist,he]

/-- Both copies acquire the actual upper factor twist. -/
theorem Aligned.growing (h : H.Aligned L) (F : B.FactorCatalog)
    {p : B.Presentation x} (ht : p.t = 1) (j : Fin p.t) (he : U = V + p.added)
    (boundary : L.key.G = Index.splitEven 0 → B.C.dim (p.gl j) ≠ 1) :
    ∃ q : B.Presentation H.key, q.residual = L.key ∧ q.t = 1 ∧
      ∀ k, q.gl k = B.C.twist H.factor.eta (p.gl j) := by
  apply F.insert_pair h.family
  · rw [H.eq,L.eq,H.factor.twisted,L.factor.twisted,← h.twist]
    refine (congrArg (Multiset.map (B.C.twist H.factor.eta)) he).trans ?_
    rw [Presentation.added_one ht j,
      Multiset.map_add,Multiset.map_add,Multiset.map_singleton,add_assoc]
  rw [B.twist_dim _ H.factor.isCharacter]
  exact boundary

end Side
end Langlands.Endoscopy.Classification.PacketTable
