import Langlands.Endoscopy.Classification.ChartInductionProof
import Langlands.Endoscopy.Classification.ResidualInductionProof

/-! # Repeated self-dual blocks and proper presentations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind CoTempered CoTempered.PacketCoordinates _root_.Matrix
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- The second conjugate dual has the original trace, since the square of
conjugation is inner. Block characters separate the catalogue. -/
theorem TensorCatalog.dual_involutive {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.TensorCatalog ρ)
    (A : PacketCoordinates B) : Function.Involutive B.C.dualConj := by
  intro b
  let x := A.base
  apply ((starCatalog A M.toBlockModels M.compatible).2 x).injective
  funext z
  refine ((M.dual x.G x.field_eq _).trace_eq z).trans ?_
  refine ((M.dual x.G x.field_eq b).trace_eq _).trans ?_
  rw [map_inv (familyConj x.G).c, inv_inv, (familyConj x.G).twice, map_mul, map_mul, map_inv,
    Units.val_mul, Units.val_mul, trace_units_conj']

/-- A repeated self-dual block may be of either parity. -/
def RepeatedSelfDual (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Prop :=
  ∃ b, B.C.dualConj b = b ∧ 2 ≤ (B.P x).blocks.count b

theorem ProperInduction.repeated (p : B.ProperInduction x) (j : Fin p.t)
    (he : B.C.dualConj (p.gl j) = p.gl j) : B.RepeatedSelfDual x := by
  refine ⟨p.gl j, he, ?_⟩
  have h₁ : 0 < (Finset.univ.val.map p.gl).count (p.gl j) :=
    Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨j,by simp,rfl⟩)
  have h₂ : 0 < (Finset.univ.val.map (B.C.dualConj ∘ p.gl)).count (p.gl j) :=
    Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨j,by simp,he⟩)
  rw [p.blocks, Multiset.count_add, Multiset.count_add]
  omega

theorem Presentation.repeated (p : B.Presentation x) (ht : 0 < p.t) : B.RepeatedSelfDual x :=
  (p.proper ht).repeated ⟨0,ht⟩ (p.selfDual _)

namespace PairRemoval
open private place_pair boundary from Langlands.Endoscopy.Classification.PairRemoval

/-- Remove a prescribed block, retaining the convention at split degree zero. -/
theorem prescribed (h : B.PairRemoval x) (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    {b : B.C.Block} (hb : b ∈ (B.P x).bad ∨ B.C.goodType (B.P x).group b)
    {s : Multiset B.C.Block} (hs : (B.P x).blocks = s + {b} + {B.C.dualConj b}) :
    ∃ p : B.ProperInduction x, p.t = 1 ∧ (∀ j, p.gl j = b) ∧ (B.P p.residual).blocks = s := by
  obtain ⟨y,hxy,rfl,hg⟩ := h.closed b s hb hs
  obtain ⟨e,hl,hr⟩ := place_pair h y b hb hs hg
  refine ⟨{ residual := y
            same := hxy
            t := 1
            positive := Nat.one_pos
            gl := fun _ => b
            balance := ?_
            boundary := boundary h hp ht y b hs
            blocks := ?_
            places := e
            keeps := hl
            inserts := hr },rfl,fun _ => rfl,rfl⟩
  · rw [← B.degree x, ← B.degree y, hs]
    simp [ECR.Catalog.dimension, h.dualDim, two_mul, add_assoc]
    exact add_left_comm _ _ _
  · rw [hs]
    simp [Finset.univ_unique]

/-- A repeated self-dual block can be marked by itself. -/
theorem single (h : B.PairRemoval x) (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hi : Function.Injective B.C.dualConj) {b : B.C.Block} (he : B.C.dualConj b = b)
    (hc : 2 ≤ (B.P x).blocks.count b) :
    ∃ p : B.Presentation x, p.t = 1 ∧ ∀ j, p.gl j = b := by
  have hm := Multiset.count_pos.mp (show 0 < (B.P x).blocks.count b by omega)
  have hb : b ∈ (B.P x).bad ∨ B.C.goodType (B.P x).group b := by
    rw [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.mem_add, Multiset.mem_add] at hm
    rcases hm with (hb | hm) | hm
    · exact .inl hb
    · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hm
      exact .inr ((B.P x).good j)
    · obtain ⟨c,hc,eq⟩ := Multiset.mem_map.mp hm
      exact .inl ((hi (eq.trans he.symm)) ▸ hc)
  have hle : ({b} + {b} : Multiset B.C.Block) ≤ (B.P x).blocks := by
    simpa [Multiset.replicate_succ, Multiset.singleton_add] using
      Multiset.le_count_iff_replicate_le.mp hc
  obtain ⟨s,hs⟩ := exists_add_of_le hle
  have eq : (B.P x).blocks = s + {b} + {B.C.dualConj b} := by rw [hs,he]; ac_rfl
  obtain ⟨p,hp,hb,_⟩ := h.prescribed hp ht hb eq
  exact ⟨p.asPresentation (fun j => by rw [hb j,he]),hp,hb⟩

theorem repeated_iff (h : B.PairRemoval x) (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hi : Function.Injective B.C.dualConj) : B.RepeatedSelfDual x ↔
      ∃ p : B.Presentation x, 0 < p.t := by
  constructor
  · rintro ⟨_,he,hc⟩
    obtain ⟨p,ht,_⟩ := h.single hp ht hi he hc
    exact ⟨p,ht.symm ▸ Nat.one_pos⟩
  · rintro ⟨p,ht⟩
    exact p.repeated ht

end PairRemoval

namespace ProperInduction
variable (p : B.ProperInduction x)

/-- Without a repeated self-dual block no new good place can occur. -/
theorem keep_surjective (h : B.PairRemoval x) (hn : ¬ B.RepeatedSelfDual x) :
    Function.Surjective p.keep := by
  intro j
  obtain ⟨k,rfl⟩ := p.places.surjective j
  rcases k with k | ⟨⟨k,hk⟩,_⟩
  · exact ⟨k,rfl⟩
  · exact (hn (p.repeated k (h.goodDual _ hk))).elim

/-- Here the actual representatives coincide before taking the component quotient. -/
theorem pad_arthur (h : B.PairRemoval x) (hn : ¬ B.RepeatedSelfDual x) :
    pad p.keep (B.P p.residual).sArthur = (B.P x).sArthur := by
  funext j
  obtain ⟨k,rfl⟩ := p.keep_surjective h hn j
  refine (congrFun (project_pad p.keep (B.P p.residual).sArthur) k).trans ?_
  simp only [ECR.Parameter.sArthur_eq, arthurElement, p.kept]

end ProperInduction
end Langlands.Endoscopy.Classification.PacketTable
