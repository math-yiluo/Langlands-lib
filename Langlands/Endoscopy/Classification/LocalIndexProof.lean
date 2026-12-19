import Langlands.Endoscopy.Classification.LocalIndexStatement

/-! # Reindexing the matched tests at the orthogonal endpoint -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis
open scoped Classical

universe u v w i g r o a

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

private lemma corr_ne (H : B.C.G) : B.correction H ≠ 0 := by
  unfold correction
  split <;> norm_num

private lemma component_eq (hB : B.TrivialEndpoint) (H : B.C.G) :
    ((B.C.kind H).index : ℂ) = B.correction H * B.pointIndex H := by
  by_cases h : B.index H = Index.splitEven 0
  · have ht : B.pointIndex H = 1 := by
      have := hB H h
      rw [pointIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff']
      intro x
      rw [Subsingleton.elim x 1]
      exact Subgroup.one_mem _
    simp [ht, correction, B.kind, h, Index.splitEven, Index.kind, ECR.Kind.index]
  rw [correction, ite_eq_right h, one_mul]
  by_cases hG : B.C.kind H = .evenO
  · have hp : 0 < (B.index H).degree := by
      rw [B.kind] at hG
      generalize B.index H = G at h hG ⊢
      cases G with
      | evenO n η v =>
        cases n with
        | zero =>
          obtain rfl := v rfl
          exact (h rfl).elim
        | succ n => simp [Index.degree]
      | _ => contradiction
    rw [pointIndex, B.components H hp]
  have ht : B.pointIndex H = 1 := by
    rw [pointIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff']
    exact B.Y.connected H hG
  rw [ht]
  cases hK : B.C.kind H <;> first | exact (hG hK).elim | rfl

private lemma reweight (hB : B.TrivialEndpoint) (H : B.C.G) (v : ℂ) :
    (B.pointIndex H : ℂ)⁻¹ * v = B.correction H * (((B.C.kind H).index : ℂ)⁻¹ * v) := by
  rw [component_eq hB, mul_inv, mul_assoc, mul_inv_cancel_left₀ (corr_ne H)]

private lemma point_eq (hB : B.TrivialEndpoint) (P : ECR.Parameter.{u,v,w,i} B.C)
    (π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P) (s : A P.I) (f : B.S.Test P.group) :
    B.pointDistribution P π s f = B.correction P.group * B.S.distribution P π s f :=
  reweight hB P.group _

private lemma product_eq (hB : B.TrivialEndpoint) {P : ECR.Parameter.{u,v,w,i} B.C}
    {s : A P.I} (E : ECR.Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o} B.S P s) (h : E.Tests) :
    B.pointProduct E h =
      (B.correction E.split.pos.param.group * B.correction E.split.neg.param.group) * E.value h := by
  rw [pointProduct, point_eq hB, point_eq hB, mul_mul_mul_comm]
  rfl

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

private lemma connected_scale (P : ECR.Parameter.{u,v,w,i} B.C)
    (π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P)
    (z : ℂ) (h : B.S.ConnectedTest P.group) :
    B.S.connectedValue P π (B.scale P.group z h) = z * B.S.connectedValue P π h := by
  unfold ECR.Spectrum.connectedValue ECR.Spectrum.distribution
  rw [mul_left_comm z]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht : B.S.theta P.group (π.label j) (B.scale P.group z h).val =
      z * B.S.theta P.group (π.label j) h.val :=
    map_smul ((B.Y.group P.group).theta (π.label j)) z (h.val : SchwartzBruhat (B.Y.group P.group).X)
  rw [ht, mul_left_comm]

private lemma product_scale {P : ECR.Parameter.{u,v,w,i} B.C} {s : A P.I}
    (E : ECR.Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o} B.S P s) (z : ℂ) (h : E.Tests) :
    E.value (B.scale _ z h.1, h.2) = z * E.value h := by
  change B.S.connectedValue E.split.pos.param E.posPacket (B.scale _ z h.1) *
    B.S.connectedValue E.split.neg.param E.negPacket h.2 = _
  rw [connected_scale, mul_assoc]
  rfl

private lemma tensor_scale {H J : B.C.G} (z : ℂ) (h : B.S.ConnectedTest H)
    (k : B.S.ConnectedTest J) :
    B.S.tensor (B.scale H z h) k = z • B.S.tensor h k := by
  funext x
  exact mul_assoc z (h.val.val x.1) (k.val.val x.2)

namespace Transfers
variable (D : Transfers.{u,v,w,i,g,r,o,a} B) (x : Key K)

private lemma principal_iff (hB : B.TrivialEndpoint) : D.PointECR1 x ↔ D.row.ECR1 x := by
  symm
  refine forall_congr' fun f => ?_
  let G := (B.P x).group
  refine (scaleEquiv G (inv_ne_zero (corr_ne G))).forall_congr fun h => ?_
  change ((D.L x).matching (D.L x).principal f (B.scale G (B.correction G)⁻¹ h) →
      (D.L x).extendedTheta f = B.S.connectedValue (B.P x) (B.packet x) h) ↔
    (_ → (D.L x).extendedTheta f = B.pointDistribution (B.P x) (B.packet x) 0
      (B.scale G (B.correction G)⁻¹ h).val)
  rw [point_eq hB]
  change _ ↔ (_ → _ = B.correction G * B.S.connectedValue (B.P x) (B.packet x)
    (B.scale G (B.correction G)⁻¹ h))
  rw [connected_scale, mul_inv_cancel_left₀ (corr_ne G)]
  rfl

/-- Keep the full test fixed and reindex the first connected test. -/
private lemma matches_iff (hB : B.TrivialEndpoint) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) (t : ℂ) :
    (∀ h, (D.E x s).Matches f h →
      B.pointProduct (D.E x s) h = B.correction (B.P x).group * t) ↔
    ∀ h, (D.row.E x s).Matches f h → (D.row.E x s).value h = t := by
  let E := D.E x s
  let G := (B.P x).group
  let H := E.split.pos.param.group
  let J := E.split.neg.param.group
  let z := B.tensorRatio G H J
  have hHJ := mul_ne_zero (corr_ne H) (corr_ne J)
  have hz : z ≠ 0 := div_ne_zero (corr_ne G) hHJ
  have hz' : B.correction H * B.correction J * z = B.correction G :=
    mul_div_cancel₀ _ hHJ
  symm
  refine ((scaleEquiv H hz).prodCongr (Equiv.refl (B.S.ConnectedTest J))).forall_congr fun h => ?_
  have hm : (D.row.E x s).Matches f h ↔ E.Matches f (B.scale H z h.1, h.2) := by
    change D.transfer.matching G H J E.xi f (z • B.S.tensor h.1 h.2) ↔
      D.transfer.matching G H J E.xi f (B.S.tensor (B.scale H z h.1) h.2)
    rw [tensor_scale]
  change ((D.row.E x s).Matches f h → E.value h = t) ↔
    (E.Matches f (B.scale H z h.1, h.2) →
      B.pointProduct E (B.scale H z h.1, h.2) = B.correction G * t)
  rw [hm, product_eq hB, product_scale, ← mul_assoc, hz', mul_right_inj' (corr_ne G)]

private lemma endoscopic_iff (hB : B.TrivialEndpoint) : D.PointECR2 x ↔ D.row.ECR2 x := by
  refine forall_congr' fun s => forall_congr' fun f => imp_congr_right fun _ => ?_
  rw [point_eq hB]
  exact matches_iff D x hB s f _

namespace Operators
variable {D} (R : D.Operators)

private lemma value_eq (hB : B.TrivialEndpoint) (p : B.Presentation x) (z : p.Word)
    (f : B.S.Test (B.P x).group) : R.pointValue p z f = B.correction (B.P x).group * R.value p z f :=
  reweight hB (B.P x).group _

private lemma alir_iff (hB : B.TrivialEndpoint) : R.PointALIR x ↔ R.row.ALIR x := by
  refine and_congr Iff.rfl (forall_congr' fun p => forall_congr' fun z => forall_congr' fun f => ?_)
  dsimp only
  rw [point_eq hB, value_eq x R hB, mul_right_inj' (corr_ne _)]
  exact and_congr Iff.rfl (imp_congr_right fun _ => matches_iff D x hB _ f (R.value p z f))

end Operators
end Transfers
end PacketTable

open PacketTable

theorem localIndex : LocalIndexStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B hB
  refine ⟨component_eq hB, fun P π => ⟨point_eq hB P π, fun h => point_eq hB P π 0 h.val⟩,
    fun E h => product_eq hB E h, fun D x => ?_⟩
  exact ⟨D.principal_iff x hB, D.endoscopic_iff x hB, fun R =>
    ⟨R.value_eq x hB, R.alir_iff x hB⟩⟩

end Langlands.Endoscopy.Classification
