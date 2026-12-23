import Langlands.Endoscopy.Classification.LocalAubertInstallation
import Langlands.Endoscopy.Classification.LocalAubertRangeProof

/-! # Tempered transfer on the extended packet table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}

/-- A twist of either part of a tempered parameter is tempered.
The Arthur dimensions are unchanged by the endoscopic character. -/
theorem Side.tempered_of_le {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M)
    (hM : M ≤ (B.P x).blocks) (hp : ∀ y, B.Presents y)
    (ht : x.G.Tempered x.ψ) : d.key.G.Tempered d.key.ψ := by
  apply (hp d.key).2.mpr
  intro b hb
  rw [d.eq, d.factor.twisted] at hb
  obtain ⟨b, h, rfl⟩ := Multiset.mem_map.mp hb
  rw [B.twist_arthur _ d.factor.isCharacter]
  exact (hp x).2.mp ht b (Multiset.mem_of_le hM h)

namespace AubertFamily
variable (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- Keep the two matching relations and the ordered twisted keys.
The new table supplies all three packets in the second relation. -/
def transfers : U.extend.Transfers.{u,v,w,i,g,r,o,a} where
  gl x :=
    let Y := D.gl x
    ⟨Y.glGroup, Y.rep, Y.extension, Y.twist, Y.intertwines, Y.Embedding, Y.principal, Y.matching⟩
  transfer := D.transfer
  choice x s :=
    let d := D.choice x s
    ⟨⟨d.pos.key, d.pos.factor, d.pos.eq⟩, ⟨d.neg.key, d.neg.factor, d.neg.eq⟩, d.xi, d.induced⟩

theorem transfers_row : (U.transfers D).row = U.transfers D.row := rfl

variable (hp : ∀ y, B.Presents y) {x : Key K} (ht : x.G.Tempered x.ψ)
include hp ht

/-- At a tempered key both endoscopic packets are unchanged, even for a
trivial component class where strict descent is unavailable. -/
theorem endoscopic_eq (s : A (B.P x).I) : (U.transfers D).E x s = D.E x s := by
  let d := D.choice x s
  have e := Generic.split_blocks (P := B.P x) s
  have h₁ := d.pos.tempered_of_le (by rw [← e]; exact le_self_add) hp ht
  have h₂ := d.neg.tempered_of_le (by rw [← e]; exact le_add_self) hp ht
  change (U.transfers D).E x s = B.endoscopic d
  unfold endoscopic
  rw [← U.extend_tempered h₁, ← U.extend_tempered h₂]
  rfl

omit hp in
theorem paired_iff : U.extend.Paired x ↔ B.Paired x := by
  unfold Paired sign
  rw [U.extend_tempered ht]
  rfl

theorem tempered_iff :
    (U.extend.Paired x ∧ (U.transfers D).ECR1 x ∧ (U.transfers D).ECR2 x) ↔
    (B.Paired x ∧ D.ECR1 x ∧ D.ECR2 x) := by
  refine and_congr (U.paired_iff ht) (and_congr ?_ (forall_congr' fun s => ?_))
  · unfold Transfers.ECR1
    rw [U.extend_tempered ht]
    rfl
  · rw [U.endoscopic_eq D hp ht s, U.extend_tempered ht]
    rfl

theorem point_iff :
    ((U.transfers D).PointECR1 x ∧ (U.transfers D).PointECR2 x) ↔
    (D.PointECR1 x ∧ D.PointECR2 x) := by
  refine and_congr ?_ (forall_congr' fun s => ?_)
  · unfold Transfers.PointECR1
    rw [U.extend_tempered ht]
    rfl
  · rw [U.endoscopic_eq D hp ht s, U.extend_tempered ht]
    rfl

omit hp in
theorem subset_iff : U.extend.TemperedSubset x ↔ B.TemperedSubset x := by
  unfold TemperedSubset
  rw [U.extend_tempered ht]
  rfl

end AubertFamily
end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {n : ℕ}
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (R : ∀ K, ((F K).transfers (L.transfer K)).Operators)

/-- The presentations and matching relations of the original system with
operators supplied on the residual supports of the extended assignment. -/
def extend : LocalSystem.{u,v,w,i,g,r,o,a} W where
  table K := (F K).extend
  presents := L.presents
  transfer K := (F K).transfers (L.transfer K)
  ops := R

/-- The row version of the tempered input survives the change of packets
without any hypothesis on their agreement on the overlap. -/
theorem extend_tempered (G : Index (Quadratic W)) :
    (L.extend F R).row.TemperedInput G ↔ L.row.TemperedInput G := by
  refine forall_congr' fun I => imp_congr_right fun _ => forall_congr' fun φ =>
    imp_congr_right fun ht => ?_
  let U := F I.extension
  exact and_congr (U.tempered_iff (L.row.transfer _) (L.presents _) (x := I.key φ) ht)
    (U.subset_iff (x := I.key φ) ht)

theorem extend_hypothesis511 (C : Comparisons W) (G : Index (Quadratic W)) :
    ((L.extend F R).row.claims C).Hypothesis511 G ↔ (L.row.claims C).Hypothesis511 G :=
  ((L.extend F R).row.boundary C G).2.1.trans
    ((L.extend_tempered F R G).trans (L.row.boundary C G).2.1.symm)

theorem extend_point_tempered (G : Index (Quadratic W)) :
    (L.extend F R).PointTemperedInput G ↔ L.PointTemperedInput G := by
  refine forall_congr' fun I => imp_congr_right fun _ => forall_congr' fun φ =>
    imp_congr_right fun ht => and_congr (and_congr ?_ ?_) ?_
  · exact (F I.extension).paired_iff (x := I.key φ) ht
  · exact (F I.extension).point_iff (L.transfer _) (L.presents _) (x := I.key φ) ht
  · exact (F I.extension).subset_iff (x := I.key φ) ht

end LocalSystem
end Langlands.Endoscopy.Classification
