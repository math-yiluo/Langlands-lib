import Langlands.Endoscopy.Classification.LocalIndexProof
import Langlands.Endoscopy.Classification.LocalAubertTransfer
import Langlands.Endoscopy.Classification.LocalAubertModels

/-! # Changing the index in principal transfer of virtual characters -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis
open private corr_ne scaleEquiv from Langlands.Endoscopy.Classification.LocalIndexProof
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The formal packet with the index of the identity subgroup of rational points. -/
def pointVirtualPacket (P : ECR.Parameter.{u,v,w,i} B.C)
    (Q : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) (s : A P.I) : B.S.Irr P.group →₀ ℂ :=
  ∑ j, Finsupp.single (Q.label j)
    ((↑(B.pointIndex P.group) : ℂ)⁻¹ * Q.pairing j (P.family.centralRelations.mkQ s))

/-- Change a finite virtual character from point to row coordinates. -/
def rowVirtualEquiv (H : B.C.G) : (B.S.Irr H →₀ ℂ) ≃ₗ[ℂ] (B.S.Irr H →₀ ℂ) :=
  LinearEquiv.smulOfNeZero ℂ _ (B.correction H)⁻¹ (inv_ne_zero (corr_ne H))

theorem realize_pointVirtualPacket (P : ECR.Parameter.{u,v,w,i} B.C)
    (Q : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) (s : A P.I) (f : B.S.Test P.group) :
    B.S.realize P.group (B.pointVirtualPacket P Q (s + P.sArthur)) f =
      B.pointDistribution P Q s f := by
  rw [pointVirtualPacket, pointDistribution, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (B.S.realize_single (G := P.group) (Q.label j) _ f).trans (mul_assoc _ _ _)

theorem rowVirtualEquiv_pointVirtualPacket (he : B.TrivialEndpoint)
    (P : ECR.Parameter.{u,v,w,i} B.C) (Q : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P)
    (s : A P.I) : B.rowVirtualEquiv P.group (B.pointVirtualPacket P Q s) =
      B.S.virtualPacket P Q s := by
  simp only [rowVirtualEquiv, pointVirtualPacket, ECR.Spectrum.virtualPacket,
    LinearEquiv.smulOfNeZero_apply, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(localIndex.{u,v,w,i,g,r,o,0} he).1 P.group, mul_inv, mul_assoc]

private theorem scale_combination {H : B.C.G} (L : B.S.Irr H → B.S.Test H → ℂ)
    (v : B.S.Irr H →₀ ℂ) (t : B.S.ConnectedTest H)
    (h : ∀ π, L π (B.scale H (B.correction H)⁻¹ t).val = (B.correction H)⁻¹ * L π t.val) :
    Finsupp.linearCombination ℂ L (B.rowVirtualEquiv H v) t.val =
      Finsupp.linearCombination ℂ L v (B.scale H (B.correction H)⁻¹ t).val := by
  rw [rowVirtualEquiv, LinearEquiv.smulOfNeZero_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, h]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem realize_rowVirtualEquiv (H : B.C.G) (v : B.S.Irr H →₀ ℂ) (t : B.S.ConnectedTest H) :
    B.S.realize H (B.rowVirtualEquiv H v) t.val =
      B.S.realize H v (B.scale H (B.correction H)⁻¹ t).val := by
  apply B.scale_combination (B.S.theta H)
  exact fun π => map_smul ((B.Y.group H).theta π) _ (t.val : SchwartzBruhat (B.Y.group H).X)

theorem duality_rowVirtualEquiv (M : B.Models) (P : ECR.Parameter.{u,v,w,i} B.C)
    (s : A P.I) (v : B.S.Irr P.group →₀ ℂ) (t : B.S.ConnectedTest P.group) :
    (B.duality M).realize P s (B.rowVirtualEquiv P.group v) t.val =
      (B.duality M).realize P s v (B.scale P.group (B.correction P.group)⁻¹ t).val := by
  apply B.scale_combination ((B.duality M).virtual P s)
  intro π
  simp only [duality]
  split
  · exact map_smul ((M P.group).outer π) _ (t.val : SchwartzBruhat (B.Y.group P.group).X)
  · exact map_smul ((M P.group).inner π) _ (t.val : SchwartzBruhat (B.Y.group P.group).X)

variable {B}

/-- Rescaling the connected test and the virtual input together preserves
principal compatibility for every pair of twisted distributions. -/
theorem Transfers.principalAubert_row_iff (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (M : B.Models) (Θ T : AubertFamily.Twisted D x) :
    D.row.PrincipalAubert x (B.duality M) Θ T ↔ D.PrincipalAubert x (B.duality M) Θ T := by
  let H := (B.P x).group
  let e := scaleEquiv H (inv_ne_zero (corr_ne H))
  symm
  refine (B.rowVirtualEquiv H).toEquiv.forall_congr fun v => imp_congr ?_ ?_
  · symm
    refine forall_congr' fun f => e.forall_congr fun t => imp_congr_right fun _ => ?_
    exact congrArg (Θ f = ·) (B.realize_rowVirtualEquiv H v t) |>.to_iff
  · symm
    refine forall_congr' fun f => e.forall_congr fun t => imp_congr_right fun _ => ?_
    exact congrArg (T f = ·) (B.duality_rowVirtualEquiv M (B.P x) 0 v t) |>.to_iff

end Langlands.Endoscopy.Classification.PacketTable
