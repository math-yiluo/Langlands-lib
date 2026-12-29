import Langlands.Endoscopy.Classification.WordPairs
import Langlands.Endoscopy.Classification.PairedRemainder

/-! # When the residual parameter has no further self-dual GL step -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open CoTempered
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- A pair that must stay in the split plane under the Levi convention. -/
def PlanePair (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (b : B.C.Block) : Prop :=
  x.G = Index.splitEven 1 ∧ B.C.dualConj b = b ∧ B.C.dim b = 1 ∧
    (B.P x).blocks = {b} + {b}

/-- The endpoint for removal of self-dual GL pairs. Non-self-dual pairs can remain. -/
def TerminalResidual (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Prop :=
  ¬ B.RepeatedSelfDual x ∨ ∃ b, B.PlanePair x b

private theorem split_small {G H : Index (Quadratic W)} (h : G.SameFamily H)
    (e : G = Index.splitEven 1) (lt : H.Smaller G) : H = Index.splitEven 0 := by
  subst G
  cases H <;> simp [Index.splitEven,Index.SameFamily,Index.Smaller,Index.degree] at h lt ⊢
  exact ⟨by omega,h.symm⟩

theorem TerminalResidual.empty (h : B.TerminalResidual x) (p : B.Presentation x) : p.t = 0 := by
  by_contra! hn
  have ht := Nat.pos_of_ne_zero hn
  rcases h with h | ⟨b,he,_⟩
  · exact h (p.repeated ht)
  let j : Fin p.t := ⟨0,ht⟩
  have hz := split_small p.same he (p.proper ht).smaller
  have hp : 0 < B.C.dim (p.gl j) := Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
  have hd : B.C.dim (p.gl j) < x.G.degree := (p.proper ht).gl_smaller j
  rw [he] at hd
  change B.C.dim (p.gl j) < 2 at hd
  exact p.boundary hz ht (show B.C.dim (p.gl j) = 1 by omega)

namespace PairRemoval
open private place_pair from Langlands.Endoscopy.Classification.PairRemoval
open private split_plane from Langlands.Endoscopy.CoTempered.GoodPartKeysProof

/-- The only obstruction to deleting a prescribed repeated self-dual block is the split plane. -/
theorem single_or_plane (h : B.PairRemoval x) (hi : Function.Injective B.C.dualConj)
    {b : B.C.Block} (he : B.C.dualConj b = b) (hc : 2 ≤ (B.P x).blocks.count b) :
    B.PlanePair x b ∨ ∃ p : B.Presentation x, p.t = 1 ∧ ∀ j, p.gl j = b := by
  have hm := Multiset.count_pos.mp (show 0 < (B.P x).blocks.count b by omega)
  have hb : b ∈ (B.P x).bad ∨ B.C.goodType (B.P x).group b := by
    rw [ECR.Parameter.blocks,ECR.Catalog.expand,Multiset.mem_add,Multiset.mem_add] at hm
    rcases hm with (hb | hm) | hm
    · exact .inl hb
    · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hm
      exact .inr ((B.P x).good j)
    · obtain ⟨c,hc,eq⟩ := Multiset.mem_map.mp hm
      exact .inl ((hi (eq.trans he.symm)) ▸ hc)
  have hle : ({b} + {b} : Multiset B.C.Block) ≤ (B.P x).blocks := by
    simpa [Multiset.replicate_succ,Multiset.singleton_add] using
      Multiset.le_count_iff_replicate_le.mp hc
  obtain ⟨s,hs⟩ := exists_add_of_le hle
  have eq : (B.P x).blocks = s + {b} + {B.C.dualConj b} := by rw [hs,he]; ac_rfl
  obtain ⟨y,hxy,rfl,hg⟩ := h.closed b s hb eq
  by_cases hbd : y.G = Index.splitEven 0 → B.C.dim b ≠ 1
  · obtain ⟨e,hl,hr⟩ := place_pair h y b hb eq hg
    refine .inr ⟨{ residual := y
                   same := hxy
                   t := 1
                   gl := fun _ => b
                   selfDual := fun _ => he
                   balance := ?_
                   boundary := fun hy _ => hbd hy
                   empty := fun ht => (Nat.one_ne_zero ht).elim
                   blocks := ?_
                   places := e
                   keeps := hl
                   inserts := hr },rfl,fun _ => rfl⟩
    · rw [← B.degree x,← B.degree y,eq]
      simp [ECR.Catalog.dimension,he,two_mul,add_assoc]
      exact add_left_comm _ _ _
    · rw [eq]
      simp [Finset.univ_unique]
  push Not at hbd
  obtain ⟨hy,hd⟩ := hbd
  have hy0 := blocks_eq_zero_of_dimension_eq_zero (B := B) (B.P y).blocks (by rw [B.degree,hy]; rfl)
  rw [hy0,zero_add,he] at eq
  exact .inl ⟨split_plane hxy hy (by rw [← B.degree x,eq]; simp [ECR.Catalog.dimension,hd]),he,hd,eq⟩

theorem terminal_iff (h : B.PairRemoval x) (hi : Function.Injective B.C.dualConj) :
    B.TerminalResidual x ↔ ∀ p : B.Presentation x, p.t ≠ 1 := by
  refine ⟨fun ht p => by rw [ht.empty p]; exact Nat.zero_ne_one,fun hn => ?_⟩
  by_cases hr : B.RepeatedSelfDual x
  · obtain ⟨b,hb,hc⟩ := hr
    rcases h.single_or_plane hi hb hc with hp | ⟨p,e,_⟩
    · exact .inr ⟨b,hp⟩
    exact (hn p e).elim
  exact .inl hr

end PairRemoval
end Langlands.Endoscopy.Classification.PacketTable
