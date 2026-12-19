import Langlands.Endoscopy.Generic.SplitTrace
import Langlands.Endoscopy.Generic.ConnectedDistribution
import Langlands.Endoscopy.ECR.ParabolicDescentProof

/-! # Connected trace transfer on finite tensor sums -/

namespace Langlands.Endoscopy.Generic
open ECR ECR.Parabolic

universe u v w i g r o j b a

/-- The connected trace identity for a matching sum of tensors, including the empty sum. -/
theorem splitTrace : SplitTraceStatement.{u,v,w,i,g,r,o,j,b,a} := by
  intro C S P R I _ L x s hs hq D J K _ _ H N hP hH hN f θ hθ n h α β hα hβ rel hm
  obtain ⟨hsupp, htrace⟩ := ((connectedDistribution P).2.2 L.q L.presents).2
    R L.packet L.ρ hP L.pairing f θ hθ |>.2 s x hs hq
  calc
    ∑ y : J × K, ∑ m, α m y.1 * β m y.2 = ∑ m, D.value (h m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have pos := (((connectedDistribution D.split.pos.param).2.2 H.q H.presents).2
        D.posPacket H.packet H.ρ hH H.pairing (h m).1 (α m) (hα m)).1
      have neg := (((connectedDistribution D.split.neg.param).2.2 N.q N.presents).2
        D.negPacket N.packet N.ρ hN N.pairing (h m).2 (β m) (hβ m)).1
      rw [Endoscopic.value, pos, neg, Fintype.sum_prod_type]
      exact (Finset.sum_mul_sum Finset.univ Finset.univ (α m) (β m)).symm
    _ = S.distribution P R s f.val := rel.apply hsupp hm
    _ = ∑ i, L.η i x * θ i := htrace

end Langlands.Endoscopy.Generic
