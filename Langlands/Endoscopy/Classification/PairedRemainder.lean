import Langlands.Endoscopy.Classification.PairRemoval
import Langlands.Endoscopy.CoTempered.GoodPartKeysProof

/-! # Stability of the paired multiset description under deletion -/

noncomputable section
namespace Langlands.Endoscopy
open scoped Classical
universe u v w i g r o

namespace ECR.Parameter
variable {C : Catalog.{u,v,w}} (P : Parameter.{u,v,w,i} C)

/-- The decomposition needed to realize a residual multiset in the same tower.
Only the unpaired summands must have the prescribed type. -/
def GoodAndPaired (R : Multiset C.Block) : Prop :=
  ∃ L J : Multiset C.Block, (∀ c ∈ L, C.goodType P.group c) ∧ R = L + J + J.map C.dualConj

theorem delete_pair (b : C.Block) (R : Multiset C.Block)
    (fixed : ∀ c, C.goodType P.group c → C.dualConj c = c)
    (hb : b ∈ P.bad ∨ C.goodType P.group b)
    (hr : P.blocks = R + {b} + {C.dualConj b}) : P.GoodAndPaired R := by
  let S := Finset.univ.val.map P.block
  have goodS : ∀ c ∈ S, C.goodType P.group c := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hc
    exact P.good j
  change P.bad + S + P.bad.map C.dualConj = _ at hr
  rcases hb with hb | hb
  · obtain ⟨J,hJ⟩ := Multiset.exists_cons_of_mem hb
    refine ⟨S,J,goodS,?_⟩
    rw [hJ, Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add] at hr
    apply add_right_cancel (b := ({b} + {C.dualConj b} : Multiset C.Block))
    rw [← add_assoc R, ← hr]
    ac_rfl
  · have h₁ : b ∉ P.bad := fun h => (P.other b h).1 hb
    have h₂ : b ∉ P.bad.map C.dualConj := by
      intro h
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp h
      exact (P.other c hc).2 hb
    rw [fixed b hb] at hr
    have hc := congrArg (Multiset.count b) hr
    simp only [Multiset.count_add, Multiset.count_eq_zero_of_notMem h₁,
      Multiset.count_eq_zero_of_notMem h₂, Multiset.count_singleton_self] at hc
    have hle : ({b} + {b} : Multiset C.Block) ≤ S := by
      have h : 2 ≤ S.count b := by omega
      simpa [Multiset.replicate_succ, Multiset.singleton_add] using
        Multiset.le_count_iff_replicate_le.mp h
    obtain ⟨L,hL⟩ := exists_add_of_le hle
    refine ⟨L,P.bad,fun c h => goodS c ?_,?_⟩
    · rw [hL]
      exact Multiset.mem_add.mpr (.inr h)
    · apply add_right_cancel (b := ({b} + {b} : Multiset C.Block))
      rw [← add_assoc R, ← hr, hL]
      ac_rfl

end ECR.Parameter

namespace Classification.PacketTable
open CoTempered
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- Subtract an arbitrary hyperbolic dimension. At the even endpoint the
remaining degree zero forces the original discriminant to be trivial. -/
private theorem residual_index (G : Index (Quadratic W)) (n m : ℕ)
    (h : G.degree = n + 2 * m)
    (he : ∀ k η hk, G = .evenO k η hk → n = 0 → η = none) :
    ∃ H, RankChange G H ∧ H.degree = n := by
  suffices ∃ H, G.SameFamily H ∧ H.degree = n by
    obtain ⟨H,hs,hn⟩ := this
    exact ⟨H,⟨hs,m,hn.symm ▸ h⟩,hn⟩
  cases G with
  | oddSO k =>
    refine ⟨.oddSO (k-m), trivial, ?_⟩
    simp only [Index.degree] at h ⊢
    omega
  | sp k =>
    refine ⟨.sp (k-m), trivial, ?_⟩
    simp only [Index.degree] at h ⊢
    omega
  | evenO k η hk =>
    have h' : 2 * k = n + 2 * m := h
    refine ⟨.evenO (k-m) η (fun hz => he k η hk rfl (by omega)), rfl, ?_⟩
    simp only [Index.degree]
    omega
  | unitary E _ => exact ⟨.unitary E n,rfl,rfl⟩

/-- The deleted pairs need not be bad. The remaining multiset need only
have some expression by good summands and pairs. -/
theorem realize_remainder (H : StandardRange B) (R D : Multiset B.C.Block)
    (hr : (B.P x).GoodAndPaired R) (h : (B.P x).blocks = R + D + D.map B.C.dualConj) :
    ∃ y : Key K, RankChange x.G y.G ∧ (B.P y).blocks = R := by
  have hd : x.G.degree = B.C.dimension R + 2 * B.C.dimension D := by
    have hdual : B.C.dim ∘ B.C.dualConj = B.C.dim := funext H.dualDim
    rw [← B.degree, h, two_mul]
    simp only [ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, hdual, add_assoc]
  have hdet (hk : K = none) : B.C.det R = B.C.det (B.P x).blocks := by
    rw [h, H.pairDet hk R D]
  obtain ⟨G,hG,hdim⟩ := residual_index x.G _ _ hd (by
    intro k η hk he hz
    have hf : K = none := by rw [← x.field_eq,he]; rfl
    apply H.discriminant x k η hk he
    rw [← hdet hf, blocks_eq_zero_of_dimension_eq_zero (B := B) R hz, H.emptyDet hf])
  obtain ⟨L,J,hg,rfl⟩ := hr
  obtain ⟨y,hy,hm⟩ := H.range x G hG L J hg hdim.symm hdet
  exact ⟨y,hy.symm ▸ hG,hm⟩

theorem pairRemoval_of_range (H : StandardRange B)
    (fixed : ∀ c, B.C.goodType (B.P x).group c → B.C.dualConj c = c) : B.PairRemoval x := by
  refine ⟨H.dualDim, fixed, ?_⟩
  intro b R hb hr
  obtain ⟨y,hy,he⟩ := realize_remainder H R {b} ((B.P x).delete_pair b R fixed hb hr)
    (by simpa only [Multiset.map_singleton] using hr)
  exact ⟨y,hy.same,he,fun c => (H.sign x y hy c).symm⟩

end Classification.PacketTable
end Langlands.Endoscopy
