import Langlands.Endoscopy.CoTempered.InitialTower

/-! # The degree of the remaining unitary induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR Finsupp InitialPacking
open scoped Classical

universe t v k i g r o w u l

namespace InitialTower
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} {J : TableJacquetData B E W} {Λ : Type l}
    {N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}

theorem reaches (h : J.Actual N) (b : W) (k y : ℕ) (q p : TableIrr B)
    (hne : ascentJacquet N b k y (single q 1) p ≠ 0) : J.Reaches b q.1 (k+y) p.1 := by
  induction y generalizing p with
  | zero => exact h.reaches b 1 q k p hne
  | succ y ih =>
    let a := ascentJacquet N b k y (single q 1)
    rw [ascentJacquet,Module.End.mul_apply] at hne
    change N b (2*y+3) a p ≠ 0 at hne
    rw [← sum_single a,Finsupp.sum,map_sum,Finsupp.finsetSum_apply] at hne
    obtain ⟨z,hz,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨z.1,ih z (mem_support_iff.mp hz),?_⟩
    intro hnone
    have hzq := h b (2*y+3) z p
    rw [TableJacquetData.Count,hnone] at hzq
    apply hn
    rw [← smul_single_one,map_smul,Finsupp.smul_apply,hzq,smul_zero]

theorem balance (R : System J) (b : W) (G H : B.C.G) (n : ℕ) (h : J.Reaches b G n H) :
    (B.index G).degree = (B.index H).degree + n * (2 * J.rank b) ∧
    (R.useAt b (B.index G) ↔ R.useAt b (B.index H)) := by
  induction n generalizing H with
  | zero =>
    change G = H at h
    simp [h]
  | succ n ih =>
    obtain ⟨M,hm,hl⟩ := h
    obtain ⟨hd,he⟩ := ih M hm
    have hstep := R.tower.degree _ _ _ hl
    refine ⟨?_,he.trans (R.stable b _ _ (R.tower.family _ _ _ hl) (by omega))⟩
    rw [Nat.succ_mul]
    omega

set_option maxHeartbeats 1200000 in
theorem models (R : System J) (actual : J.Actual N) (laws : ∀ b, InitialCut.Laws (data R b))
    (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W) (levi : StandardLevi B S)
    (b : W) (k y : ℕ) (q p : TableIrr B) (hq : R.useAt b (B.index q.1))
    (hc : (B.index q.1).degree ≤ R.cap) (hne : ascentJacquet N b k y (single q 1) p ≠ 0)
    (M : Models S f N R.A q p b k y) :
    Nonempty (Models S f N (fun c => InitialCut.retained (data R c)) q p b k y) := by
  obtain ⟨hd,he⟩ := balance R _ _ _ _ (reaches actual b k y q p hne)
  refine ⟨⟨M.D,M.exchange,M.leading,M.project,?_⟩⟩
  intro hy m t hs hi
  obtain ⟨L,_,_⟩ := hs.2.2
  obtain ⟨hF,d,hd'⟩ := levi p.1 t.code.1 m L
  have ht : (data R b).eligible t.code :=
    (R.stable b _ _ hF (by omega)).mp (he.mp hq)
  let n := k - if 0 < y then 1 else 0
  have hn : n ≤ k + y := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have hb : (data R b).degree t.code + n * (data R b).step ≤ (data R b).cap := by
    change (B.index t.code.1).degree + n * (2 * J.rank b) ≤ R.cap
    have := Nat.mul_le_mul_right (2 * J.rank b) hn
    omega
  rw [(laws b).power n t.code ht hb]
  exact M.order hy m t hs hi

end InitialTower

open InitialTower

theorem initialTower : InitialTowerStatement.{t,v,k,i,g,r,o,w,u,l} := by
  intro V _ _ K B E _ _ W J R N actual laws
  refine ⟨?_,models R actual laws,?_,?_⟩
  · intro b k y q p h
    have hr := reaches actual b k y q p h
    exact ⟨hr,balance R _ _ _ _ hr⟩
  · intro b a ha h
    apply (laws b).commute a _ _ h
    · intro x
      change R.useAt b (B.index (a x).1) ↔ R.useAt b (B.index x.1)
      rw [ha]
    · intro x
      change (B.index (a x).1).degree = (B.index x.1).degree
      rw [ha]
  · intro _ T hc b σ he x
    change R.useAt b (B.index (B.P x.val.key).group) ∧
      (B.index (B.P x.val.key).group).degree ≤ R.cap
    rw [B.group_eq]
    exact ⟨(R.stable b _ _ x.property.1 x.property.2).mp he,hc x.val⟩

end Langlands.Endoscopy.CoTempered
