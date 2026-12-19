import Langlands.Endoscopy.Outer.OddFactorsStatement
import Langlands.Endoscopy.Generic.DescentProof

/-! # Symplectic factors on the negative determinant component -/

namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Packet ECR Generic
open scoped Classical

universe u v w i g r o a

/-- The determinant counts precisely the dimensions selected by the minus filter. -/
theorem minus_dimension_cast {C : Catalog.{u,v,w}} (P : Parameter.{u,v,w,i} C) (s : A P.I) :
    (C.dimension (P.minus s) : ZMod 2) = P.family.det s := by
  rw [Parameter.minus, Catalog.dimension, Multiset.map_map, ← Finset.sum_eq_multiset_sum,
    Nat.cast_sum, Finset.sum_filter]
  change _ = ∑ j, s j * (C.dim (P.block j) : ZMod 2)
  refine Finset.sum_congr rfl fun j _ => ?_
  have hbin : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hbin (s j) with h | h <;> simp [h]

private theorem even_source {Q : Type*} (G : Index Q) (h : G.kind = .evenO) :
    G.extension = none ∧ G.degree % 2 = 0 := by
  cases G <;> simp [Index.kind, Index.extension, Index.degree] at *

private theorem odd_index {Q : Type*} (G : Index Q) (he : G.extension = none)
    (h : G.degree % 2 = 1) : ∃ n, G = .sp n := by
  cases G with
  | sp n => exact ⟨n, rfl⟩
  | unitary => simp [Index.extension] at he
  | oddSO | evenO => simp [Index.degree] at h

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {M : Multiset B.C.Block}

private theorem odd_side (ht : TwistDimensions B.C) (Y : B.Side x M) (he : K = none)
    (h : B.C.dimension M % 2 = 1) :
    ∃ n, Y.key.G = .sp n ∧ B.C.dimension M = 2 * n + 1 ∧
      B.C.kind Y.factor.param.group = .symplectic := by
  have hd : Y.key.G.degree = B.C.dimension M := by
    rw [← B.degree Y.key, Y.eq, factor_dimension ht Y.factor]
  obtain ⟨n, hn⟩ := odd_index Y.key.G (Y.key.field_eq.trans he) (by rw [hd]; exact h)
  refine ⟨n, hn, ?_, ?_⟩
  · rw [← hd, hn, Index.degree]
  · rw [← Y.eq, B.kind, B.group_eq, hn, Index.kind]

/-- Both ordered factors at a negative determinant representative are symplectic. -/
theorem oddFactors : OddFactorsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B x D s hk hx htemp hs
  rw [B.kind, B.group_eq] at hk
  obtain ⟨he, heven⟩ := even_source x.G hk
  have hK := x.field_eq.symm.trans he
  have hsplit := split_blocks (P := B.P x) s
  have hsum : B.C.dimension ((B.P x).plus s) + B.C.dimension ((B.P x).minus s) =
      x.G.degree := by
    rw [← B.degree x, ← hsplit, Catalog.dimension, Catalog.dimension, Catalog.dimension,
      Multiset.map_add, Multiset.sum_add]
  have hm : B.C.dimension ((B.P x).minus s) % 2 = 1 := by
    rw [← Nat.odd_iff, ← ZMod.natCast_ne_zero_iff_odd, minus_dimension_cast]
    exact hs
  have hp : B.C.dimension ((B.P x).plus s) % 2 = 1 := by omega
  have ht : TwistDimensions B.C := fun η hη _ b =>
    ⟨B.twist_dim η hη b, B.twist_arthur η hη b⟩
  obtain ⟨a, ha, da, ka⟩ := odd_side ht (D.choice x s).pos hK hp
  obtain ⟨b, hb, db, kb⟩ := odd_side ht (D.choice x s).neg hK hm
  have h : TemperedBlocks (B.P x) := hx.2.mp htemp
  have hpos := factor_tempered ht (D.choice x s).pos.factor
    (by rw [← hsplit]; exact le_self_add) h
  have hneg := factor_tempered ht (D.choice x s).neg.factor
    (by rw [← hsplit]; exact le_add_self) h
  refine ⟨a, b, by omega, ha, hb, da, db, ?_, ?_, ka, kb, h.sArthur_eq_zero,
    hpos.sArthur_eq_zero, hneg.sArthur_eq_zero, ?_, ?_⟩
  · rw [Index.Smaller, ha, Index.degree]
    omega
  · rw [Index.Smaller, hb, Index.degree]
    omega
  · intro hy
    apply hy.2.mpr
    rw [(D.choice x s).pos.eq]
    exact hpos
  · intro hy
    apply hy.2.mpr
    rw [(D.choice x s).neg.eq]
    exact hneg

end Langlands.Endoscopy.Outer
