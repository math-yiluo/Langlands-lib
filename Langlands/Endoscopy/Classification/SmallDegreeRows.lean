import Langlands.Endoscopy.Classification.MixedDegree
import Langlands.Endoscopy.Classification.PadicExamples

/-! # Non-tempered rows through standard degree three -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Tempered Tempered.InducedLabels SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a l h
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) {x : Key K}

/-- In small degree a nontrivial Arthur factor fills the parameter or
leaves one line. In both cases the large block has Langlands dimension one. -/
theorem small_arthur_blocks (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hd : x.G.degree ≤ 3) :
    ∃ b, B.C.lDim b = 1 ∧ 2 ≤ B.C.arthurDim b ∧
      (((B.P x).blocks = {b} ∧ B.C.arthurDim b = x.G.degree) ∨
        (x.G.degree = 3 ∧ B.C.arthurDim b = 2 ∧
          ∃ c, (B.P x).blocks = {b,c} ∧ B.C.lDim c = 1 ∧ B.C.arthurDim c = 1)) := by
  obtain ⟨b,hb,hn⟩ : ∃ b ∈ (B.P x).blocks, B.C.arthurDim b ≠ 1 := by
    by_contra! h
    exact ht (hp.2.mpr h)
  have ha : 2 ≤ B.C.arthurDim b := by have := B.C.arthurPos b; omega
  obtain ⟨M,hM⟩ := Multiset.exists_cons_of_mem hb
  have h := B.degree x
  rw [hM, ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons] at h
  have hl : B.C.lDim b = 1 := by
    by_contra hne
    have hl' : 2 ≤ B.C.lDim b := by have := B.C.lPos b; omega
    have h4 : 4 ≤ B.C.dim b := Nat.mul_le_mul hl' ha
    omega
  rw [ECR.Catalog.dim, hl, one_mul] at h
  refine ⟨b,hl,ha,?_⟩
  by_cases hz : M = 0
  · subst M
    simp only [Multiset.map_zero, Multiset.sum_zero, add_zero] at h
    exact .inl ⟨hM,h⟩
  obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero hz
  obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hc
  rw [hR, Multiset.map_cons, Multiset.sum_cons] at h
  have pos (a : B.C.Block) : 0 < B.C.dim a := Nat.mul_pos (B.C.lPos a) (B.C.arthurPos a)
  have := pos c
  have hr : (R.map B.C.dim).sum = 0 := by omega
  have hc1 : B.C.lDim c * B.C.arthurDim c = 1 := show B.C.dim c = 1 by omega
  rw [Multiset.sum_eq_zero_iff] at hr
  have he : R = 0 := Multiset.eq_zero_of_forall_notMem fun a hmem =>
    (pos a).ne' (hr _ (Multiset.mem_map_of_mem _ hmem))
  exact .inr ⟨by omega,by omega,c,by rw [hM,hR,he]; rfl,
    Nat.eq_one_of_mul_eq_one_right hc1, Nat.eq_one_of_mul_eq_one_left hc1⟩

/-- Even the dimensions of the summands are distinct. -/
theorem small_arthur_nodup (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hd : x.G.degree ≤ 3) : ((B.P x).blocks.map B.C.dim).Nodup := by
  obtain ⟨b,hl,_,⟨hb,_⟩ | ⟨_,ha,c,hb,hc,hdc⟩⟩ := B.small_arthur_blocks hp ht hd
  · simp [hb]
  · simp [hb, ECR.Catalog.dim, hl, ha, hc, hdc]

/-- A paired remainder would contain two summands of equal dimension.
Dimension preservation is needed only for a pair in standard degree three. -/
theorem distinctGood_of_le_three (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hd : x.G.degree ≤ 3)
    (dual : x.G.degree = 3 → ∀ c ∈ (B.P x).bad, B.C.dim (B.C.dualConj c) = B.C.dim c) :
    B.DistinctGood x := by
  have nd := B.small_arthur_nodup hp ht hd
  have ns := Multiset.Nodup.of_map _ nd
  unfold ECR.Parameter.blocks ECR.Catalog.expand at nd ns
  refine ⟨?_, Fintype.nodup_map_univ_iff_injective.mp
    (Multiset.nodup_add.mp (Multiset.nodup_add.mp ns).1).2.1⟩
  obtain ⟨b,_,_,⟨hb,_⟩ | ⟨h3,_⟩⟩ := B.small_arthur_blocks hp ht hd
  · exact (B.single_block (P := B.P x) hb).1
  · rw [Multiset.map_add] at nd
    refine Multiset.eq_zero_of_forall_notMem fun c hc => ?_
    apply Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add nd)
      (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (.inl hc)))
    exact Multiset.mem_map.mpr ⟨_, Multiset.mem_map_of_mem _ hc, dual h3 c hc⟩

end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {G : Index (Quadratic W)}

/-- In this range the late global case is exactly the complement of the tempered range. -/
theorem globalCase_iff_of_le_three (hd : G.degree ≤ 3)
    (dual : G.degree = 3 → let C := (L.table G.extension).C
                           ∀ b, C.dim (C.dualConj b) = C.dim b) (ψ : G.Param) :
    L.GlobalCase G ψ ↔ ¬ G.Tempered ψ := by
  refine ⟨fun h => h.2.1, fun ht => ⟨?_,ht,?_⟩⟩
  · by_contra! hz
    exact ht (Index.small_parameters (by omega : G.degree ≤ 1) ψ).1
  · exact (L.table G.extension).distinctGood_of_le_three (L.presents _ (G.key ψ)) ht hd
      (fun h b _ => dual h b)

/-- Dimension compatibility of the paired summands in each coefficient field. -/
def DualDimensions : Prop := ∀ K, let C := (L.table K).C
                                 ∀ b, C.dim (C.dualConj b) = C.dim b

section Local
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {S : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {row : TablePlace.{u,v,w,i,u,max u h,o,a} → Prop → Prop}
    {N : ℕ}

/-- The mixed and proper fields are automatic through degree three. -/
theorem PadicRows.degreeRows (rows : S.PadicRows F C row N) (hd : N ≤ 3)
    (dual : N = 3 → S.DualDimensions) :
    S.DegreeRows.{u,v,w,i,h,o,a,l} F C row N := by
  refine ⟨rows, fun H eq => S.mixedInput_of_le_three C (eq.le.trans hd), ?_⟩
  intro H eq _ _ ψ ht hn
  have hg := (S.globalCase_iff_of_le_three (eq.le.trans hd)
    (fun h => dual (eq.symm.trans h) H.extension) ψ).mpr ht
  exact (hn hg.2.2).elim

end Local
end LocalSystem
end Langlands.Endoscopy.Classification
