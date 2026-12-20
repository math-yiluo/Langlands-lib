import Langlands.Endoscopy.Classification.LocalAubertRange
import Langlands.Endoscopy.Classification.LocalBoundaryProof
import Langlands.Endoscopy.Classification.LocalIndexProof
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.Classification.LocalAubertProof

/-! # Co-tempered transfers with the indices of subgroups of points -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (he : ∀ K, (L.table K).TrivialEndpoint)

include he

/-- Both character relations change their normalization, the pairing does not. -/
theorem character_row (G : Index (Quadratic W)) (ψ : G.Param) :
    L.row.Character G ψ ↔ L.PointCharacter G ψ := by
  have h := (localIndex (he _) |>.2.2.2) (L.transfer G.extension) (G.key ψ)
  exact and_congr Iff.rfl (and_congr h.1.symm h.2.1.symm)

theorem relations_row (G : Index (Quadratic W)) (ψ : G.Param) :
    L.row.Relations G ψ ↔ L.PointRelations G ψ := by
  have h := (localIndex (he _) |>.2.2.2) (L.transfer G.extension) (G.key ψ)
  exact and_congr (L.character_row he G ψ) (h.2.2 (L.ops G.extension)).2.symm

theorem pointRanges (G : Index (Quadratic W)) : L.PointRanges G := by
  have hp : L.row.PacketInput G ↔ L.PointPacketInput G :=
    and_congr (forall_congr' fun ψ => imp_congr_right fun _ => L.relations_row he G ψ)
      (forall_congr' fun H => imp_congr_right fun _ =>
        forall_congr' fun ψ => L.relations_row he H ψ)
  have ht : L.row.TemperedInput G ↔ L.PointTemperedInput G :=
    forall_congr' fun H => imp_congr_right fun _ => forall_congr' fun φ =>
      imp_congr_right fun _ => and_congr (L.character_row he H φ) Iff.rfl
  have hs (p : L.PointPacketInput G) : L.PointTemperedInput G ↔ L.Supplement G := by
    constructor
    · intro t
      exact ⟨fun H h φ hφ => (t H h φ hφ).2, fun H h _ φ hφ => (t H h.le φ hφ).1⟩
    · intro su H h φ hφ
      refine ⟨?_, su.1 H h φ hφ⟩
      rcases h.lt_or_eq with hlt | heq
      · exact (p.2 H hlt φ).1
      by_cases e : H = G
      · subst H
        exact (p.1 φ hφ).1
      · exact su.2 H heq e φ hφ
  refine ⟨hp, ht, hs, fun C => ?_⟩
  obtain ⟨p, t, step⟩ := L.row.boundary C G
  refine ⟨p.trans hp, t.trans ht, fun hb h => ?_⟩
  obtain ⟨_, _, _, old, temp⟩ := step hb h
  exact ⟨hp.mp old, (hs (hp.mp old)).mp (ht.mp temp)⟩

end LocalSystem

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}

private theorem correction_ne (H : B.C.G) : B.correction H ≠ 0 := by
  unfold correction
  split <;> norm_num

/-- Scaling by a nonzero constant permutes the connected tests. -/
private def scaleEquiv (H : B.C.G) {z : ℂ} (hz : z ≠ 0) :
    B.S.ConnectedTest H ≃ B.S.ConnectedTest H where
  toFun := B.scale H z
  invFun := B.scale H z⁻¹
  left_inv f := by
    apply Subtype.ext
    change z⁻¹ • (z • (f.val : SchwartzBruhat (B.Y.group H).X)) = f.val
    rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
  right_inv f := by
    apply Subtype.ext
    change z • (z⁻¹ • (f.val : SchwartzBruhat (B.Y.group H).X)) = f.val
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

/-- Homogeneity on connected tests survives transport along an equality of groups. -/
private theorem cast_homogeneous {G H : B.C.G} (e : G = H) (φ : B.S.Test H → ℂ) (z : ℂ)
    (hφ : ∀ p : B.S.ConnectedTest H, φ (B.scale H z p).val = z * φ p.val)
    (p : B.S.ConnectedTest G) :
    φ (e ▸ (B.scale G z p).val) = z * φ (e ▸ p.val) := by
  subst H
  exact hφ p

namespace AubertRow
variable {x : Key K} {R : InfinitesimalData.{u,v,w,l} B.C} (X : B.AubertRow R x)

/-- The point sum is the row sum times the correction of the realized group. -/
theorem pointSum_eq (he : B.TrivialEndpoint) (J : B.Duality)
    (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    X.pointSum J s f = B.correction (B.P x).group * X.sum J s f := by
  unfold pointSum sum
  rw [(localIndex.{u,v,w,i,g,r,o,0} he).1, mul_inv, mul_assoc,
    mul_inv_cancel_left₀ (correction_ne _)]

/-- Under `Virtual`, the sum at representative zero is a signed true trace on
connected tests, hence homogeneous. -/
theorem sum_scale {J : B.Duality} (hv : X.Virtual J)
    (z : ℂ) (p : B.S.ConnectedTest (B.P x).group) :
    X.sum J 0 (B.scale _ z p).val = z * X.sum J 0 p.val := by
  have hs (q : B.S.ConnectedTest (B.P x).group) : B.S.Support (B.P x) 0 q.val :=
    fun _ => ⟨fun _ => q.property, fun h => (h (B.P x).family.plus.zero_mem).elim⟩
  have ht (π : B.S.Irr (B.P x).group) :
      B.S.theta _ π (B.scale _ z p).val = z * B.S.theta _ π p.val :=
    map_smul ((B.group x).theta π) z (p.val : SchwartzBruhat (B.group x).X)
  unfold sum
  rw [mul_left_comm z]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv _ _ _ (hs _), hv _ _ _ (hs p), ht]
  ring

end AubertRow

namespace AubertFamily
variable {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (D : B.Transfers.{u,v,w,i,g,r,o,a})

section side
variable {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M)
    (ha : d.key.G.degree ≤ n ∧ d.key.G.CoTempered d.key.ψ)

theorem pointSideSum_eq (he : B.TrivialEndpoint) (f : B.S.ConnectedTest d.factor.param.group) :
    U.pointSideSum d ha f = B.correction d.factor.param.group * U.sideSum d ha f := by
  have hg := congrArg ECR.Parameter.group d.eq
  unfold pointSideSum sideSum
  rw [AubertRow.pointSum_eq _ he, congrArg B.correction hg]

theorem sideSum_scale (hv : U.Virtual) (z : ℂ) (f : B.S.ConnectedTest d.factor.param.group) :
    U.sideSum d ha (B.scale _ z f) = z * U.sideSum d ha f :=
  cast_homogeneous (congrArg ECR.Parameter.group d.eq.symm)
    ((U.source d.key ha.1 ha.2).sum U.J 0) z
    ((U.source d.key ha.1 ha.2).sum_scale (hv _ _ _) z) f

end side

variable (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)

/-- The principal transfer: rescale the connected test by the inverse correction. -/
theorem pointPrincipal_iff (he : B.TrivialEndpoint) (hv : U.Virtual) (T : Twisted D x) :
    U.PointPrincipal D x h c T ↔ U.Principal D.row x h c T := by
  let G := (B.P x).group
  let X := U.source x h c
  have hz := correction_ne (B := B) G
  symm
  refine forall_congr' fun f => (scaleEquiv _ (inv_ne_zero hz)).forall_congr fun p =>
    imp_congr_right fun _ => ?_
  change T f = X.sum U.J 0 p.val ↔ T f = X.pointSum U.J 0 (B.scale G (B.correction G)⁻¹ p).val
  rw [X.pointSum_eq he, X.sum_scale (hv _ _ _), mul_inv_cancel_left₀ hz]

private theorem tensor_cancel {z w t : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (ht : t ≠ 0)
    {a b c a' b' c' b₀ : ℂ} (ha : a' = z * a) (hb : b' = w * b₀)
    (hc : c' = t * c) (hs : b₀ = z / (w * t) * b) :
    a = b * c ↔ a' = b' * c' := by
  have eq : w * (z / (w * t) * b) * (t * c) = z * (b * c) := by
    rw [show w * (z / (w * t) * b) * (t * c) = w * t * (z / (w * t)) * (b * c) by ring,
      mul_div_cancel₀ _ (mul_ne_zero hw ht)]
  rw [ha, hb, hc, hs, eq, mul_right_inj' hz]

/-- The endoscopic transfer: rescale the positive test by the tensor ratio. -/
theorem pointEndoscopic_iff (he : B.TrivialEndpoint) (hv : U.Virtual)
    (cl : Closed (n := n) D x) :
    U.PointEndoscopic D x h c cl ↔ U.Endoscopic D.row x h c cl := by
  symm
  refine forall_congr' fun s => forall_congr' fun f => forall_congr' fun _ => ?_
  let E := D.E x s
  let G := (B.P x).group
  let H := E.split.pos.param.group
  let J := E.split.neg.param.group
  let z := B.tensorRatio G H J
  have hz : z ≠ 0 :=
    div_ne_zero (correction_ne _) (mul_ne_zero (correction_ne _) (correction_ne _))
  refine ((scaleEquiv H hz).prodCongr (Equiv.refl (B.S.ConnectedTest J))).forall_congr
    fun t => ?_
  have hm : (D.row.E x s).Matches f t ↔ E.Matches f (B.scale H z t.1, t.2) := by
    have ht : B.S.tensor (B.scale H z t.1) t.2 = z • B.S.tensor t.1 t.2 :=
      funext fun y => mul_assoc z (t.1.val.val y.1) (t.2.val.val y.2)
    change D.transfer.matching G H J E.xi f (z • B.S.tensor t.1 t.2) ↔
      D.transfer.matching G H J E.xi f (B.S.tensor (B.scale H z t.1) t.2)
    rw [ht]
  refine imp_congr hm ?_
  let p := (D.choice x s).pos
  let m := (D.choice x s).neg
  exact tensor_cancel (correction_ne _) (correction_ne _) (correction_ne _)
    ((U.source x h c).pointSum_eq he U.J s f) (U.pointSideSum_eq p (cl s).1 he (B.scale _ z t.1))
    (U.pointSideSum_eq m (cl s).2 he t.2) (U.sideSum_scale p (cl s).1 hv z t.1)

end AubertFamily
end PacketTable

open PacketTable.AubertFamily

/-- `LocalAubertRangeStatement` from the factor calculation and the co-tempered
application, given as hypotheses. -/
theorem localAubertRange_of (factors : LocalFactorsStatement.{u,v,w,i,g,r,o,a})
    (aubert : LocalAubertStatement.{u,v,w,i,g,r,o,a,l}) :
    LocalAubertRangeStatement.{u,v,w,i,g,r,o,a,l} := by
  intro W _ _ L he G
  have ranges := L.pointRanges he G
  refine ⟨ranges, ?_⟩
  intro ψ c B D x hd
  have cl : Closed (n := G.degree) D x := by
    intro s
    obtain ⟨hdim, _, good⟩ := (factors B).2.2 D x s
    obtain ⟨hp, hm⟩ := good (L.presents _) hd c
    exact ⟨⟨hdim ▸ Nat.le_add_right _ _, hp⟩, ⟨hdim ▸ Nat.le_add_left _ _, hm⟩⟩
  refine ⟨cl, fun U T hv => ?_⟩
  have hp := U.pointPrincipal_iff D x le_rfl c (he _) hv T
  have hm := U.pointEndoscopic_iff D x le_rfl c (he _) hv cl
  refine ⟨hp, hm, ?_⟩
  intro ht ha hs hpr hn hen
  obtain ⟨pair, char, free⟩ := aubert L.row G ψ c U T cl (ranges.2.1.mpr ht) ha hs hv
    (hp.mp hpr) hn (hm.mp hen)
  have point := (L.character_row he G ψ).mp char
  refine ⟨pair, char, point, free, ?_⟩
  intro s f hf t t' h1 h2
  exact (point.2.2 s f hf t h1).trans (point.2.2 s f hf t' h2).symm

/-- Point indices and exact induction ranges for both co-tempered transfers. -/
theorem localAubertRange : LocalAubertRangeStatement.{u,v,w,i,g,r,o,a,l} :=
  localAubertRange_of localFactors localAubert

end Langlands.Endoscopy.Classification
