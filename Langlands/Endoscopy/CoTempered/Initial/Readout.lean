import Langlands.Endoscopy.CoTempered.Initial.Labels
import Langlands.Endoscopy.CoTempered.JacquetAmbient
noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
  (O : InitialOperators T)


local notation "q₀" => initialInducingCode c
local notation "qπ" => initialAmbientCode c
local notation "O₀" => c.mark.ordinary
local notation "mπ" => c.mark.hnt.m₀.hnt c.mark.ρ c.X.D.factors.a c.X.D.factors.b

namespace InitialOrdinary

private theorem moveIrr {H K K' : LocalGroup.{g}} (π : H.Irr.{g,r}) (m : HalfMultisegment Λ)
    {τ : K.Irr.{g,r}} {τ' : K'.Irr.{g,r}} (e : K = K') (h : HEq τ τ')
    (hs : S.IsStandardModule π m τ) : S.IsStandardModule π m τ' := by
  subst K'
  exact eq_of_heq h ▸ hs

theorem readInducing {f : Λ → W} (h : O.ReadsAt S f q₀) :
    O.seg q₀ = c.mark.hnt.m₀.map (recordSegment f) ∧
      TableOcc.code (O.res q₀) = ⟨(B.P (O₀).key).group,(B.packet (O₀).key).label (O₀).occ⟩ := by
  apply h _ (O₀).key (O₀).occ (O₀).temp
  have h₀ := c.mark.hnt.standard₀
  rw [c.T.inducing] at h₀
  exact moveIrr _ _ (O₀).group (O₀).label h₀

theorem readAmbient {f : Λ → W} (h : O.ReadsAt S f qπ) :
    O.seg qπ = (mπ).map (recordSegment f) ∧
      TableOcc.code (O.res qπ) = ⟨(B.P c.T.τ).group,(B.packet c.T.τ).label c.T.residualOcc⟩ := by
  apply h _ c.T.τ c.T.residualOcc c.T.temp
  have hh := c.mark.hnt.isStandardModule
  rw [c.T.ambient,c.T.residual] at hh
  exact hh

theorem pullAmbient {f : Λ → W} (h : O.PullAt S f qπ) :
    ∃ pull, HalfPull O.neg pull ∧ pull qπ (List.ofFn (recordSegment f ∘ c.mark.hnt.induced.seg)) := by
  obtain ⟨pull,hp,he⟩ := h
  refine ⟨pull,hp,he _ _ _ (c.X.D.ambient.packet.label c.X.D.ambient.occ)
    (c.X.D.residual.packet.label c.X.D.residual.occ) _ ?_ ?_ c.mark.hnt.antitone
    (HasHead.of_equiv c.mark.hnt.equiv c.X.D.head)⟩
  · rw [c.T.ambient]; rfl
  · rw [c.T.ambient]; rfl

theorem dualCode : tableDualCode D.dual D.occ = q₀ := by
  have he : (B.P D.row.swap.original).group = (B.P c.pres.residual).group :=
    B.unique ((B.group_eq _).trans (B.group_eq c.pres.residual).symm)
  have hv := D.assigned.choose_spec.1 (D.assigned.choose.symm c.T.inducingOcc)
  rw [Equiv.apply_symm_apply] at hv
  have haux {p q : B.C.G} (h : p = q) (y : B.S.Irr p) :
      HEq (D.dual.dual p y) (D.dual.dual q (h ▸ y)) := by subst q; rfl
  refine Sigma.ext he ?_
  change (B.packet c.pres.residual).label c.T.inducingOcc = D.dual.dual _ (D.row.swap.old.label _) at hv
  unfold initialInducingCode
  rw [hv]
  exact haux he _

end InitialOrdinary

namespace JacquetAmbient
variable {c T D}

def initial (A : JacquetAmbient c T D) : InitialAmbientRow c T D where
  row := A.row
  assigned := A.assigned
  good := A.good
  index := A.index
  generator := A.generator
  base := c.ambientName
  keeps j := by
    change Sum.elim _ _ (c.pres.places.symm (c.pres.places (.inl j))) = _
    rw [Equiv.symm_apply_apply]; rfl
  inserts j s := by simp [StarPacketCase.ambientName]
  label := A.label
  faithful := A.reads
  fixed := A.fixed
  middle := A.middle

end JacquetAmbient
end Langlands.Endoscopy.CoTempered
