import Langlands.Endoscopy.Classification.ProperSides
import Langlands.Endoscopy.Classification.ProperOrdered
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.CoTempered.LocalHalving

/-! # One GL operator for the ordered splits with simple sides -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : A (B.P x).I}
    {p : B.Presentation x}

namespace Presentation

/-- Retain all residual coordinates and add the two entries at each new good pair. -/
def pairWord (p : B.Presentation x) (s : A (B.P x).I) : p.Word where
  flip j := if h : B.C.goodType (B.P x).group (p.gl j) then
    s (p.places (.inr (⟨j,h⟩,true))) + s (p.places (.inr (⟨j,h⟩,false))) else 0
  perm := Equiv.refl _
  preserves _ := rfl
  s₀ := project p.keep s

theorem pairWord_class (p : B.Presentation x) (s : A (B.P x).I) :
    (B.P x).family.centralRelations.mkQ (p.component (p.pairWord s)) =
      (B.P x).family.centralRelations.mkQ s := by
  have hs : (∑ j, s j • e j) = s := by funext j; simp [Finset.sum_apply,e]
  refine Eq.trans ?_ (congrArg (B.P x).family.centralRelations.mkQ hs)
  rw [← Equiv.sum_comp p.places,Fintype.sum_sum_type,Fintype.sum_prod_type,
    component,map_add,map_add]
  congr 1
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool,map_add,map_smul,map_smul,map_smul]
  have he := p.gen_place (j := j) (k := j) rfl true false
  unfold GoodFamily.gen at he
  simp [pairWord,j.property,add_smul,he]

end Presentation

namespace SimpleSides

theorem smaller (h : B.SimpleSides x s) (hp : 0 < p.t) (D : B.Transfers.{u,v,w,i,g,r,o,a}) :
    (D.choice x s).pos.key.G.Smaller x.G ∧ (D.choice x s).neg.key.G.Smaller x.G := by
  apply ((localFactors B).2.2 D x s).2.1
  intro hz
  exact h.no_padding hp ⟨0,by rw [map_zero,map_zero,hz]⟩

/-- The residual representative is the restriction of the actual endoscopic
representative. The formula for its class uses the Arthur shift on both groups. -/
theorem flip_class (h : B.SimpleSides x s) (p : B.Presentation x) :
    (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur) =
      (B.P x).family.centralRelations.mkQ (pad p.keep (project p.keep s + (B.P p.residual).sArthur)) +
      (B.P x).family.centralRelations.mkQ (p.component p.flipAll) := by
  let w := p.pairWord (s + (B.P x).sArthur)
  have hw := p.pairWord_class (s + (B.P x).sArthur)
  have ha : project p.keep (B.P x).sArthur = (B.P p.residual).sArthur := by
    rw [ECR.Parameter.sArthur_eq,ECR.Parameter.sArthur_eq]
    funext j
    have hk : (B.P x).block (p.keep j) = (B.P p.residual).block j := p.keeps j
    simp only [project,LinearMap.coe_mk,AddHom.coe_mk,arthurElement,hk]
  have ht : w.s₀ = project p.keep s + (B.P p.residual).sArthur := (map_add _ _ _).trans (by rw [ha])
  have hf : w.flip = p.flipAll.flip := funext (h.flip w hw)
  refine hw.symm.trans ?_
  change (B.P x).family.centralRelations.mkQ (p.component w) = _
  rw [Presentation.component,ht,hf,map_add]
  congr 1
  simp only [Presentation.component,Presentation.flipAll,map_zero,zero_add]

end SimpleSides
end

namespace Transfers.Operators
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}
    {s : A (B.P x).I}

/-- Only the residual signs vary with the residual representative. -/
def flipForm (R : D.Operators) (p : B.Presentation x) (t : A (B.P p.residual).I) :
    Distribution (B.group x).X :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ • ∑ j : (B.packet p.residual).Occ,
    let c := (B.packet p.residual).toSupport j
    B.sign p.residual j (t + (B.P p.residual).sArthur) •
      BaseChange.twistedDistribution (B.group x).haar (R.ind p c) (R.adm p c)
        (R.selfMap p p.flipAll c).toLinearMap

theorem ProperModel.flip (M : R.ProperModel.{u,v,w,i,g,r,o,a} x Q) (hp : 0 < p.t)
    (h : B.SimpleSides x s) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) Q s f = R.flipForm p (project p.keep s) f := by
  obtain ⟨A,d,hm,_,ha⟩ := (M.compare p hp).1
  refine (distribution_of_matches (B := B) ha s f).trans ((d.distribution s f).trans ?_)
  simp only [ComponentAction.value,flipForm,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  let t := project p.keep s + (B.P p.residual).sArthur
  let c := (B.packet p.residual).toSupport j
  have e : (A.act j ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))).toLinearMap =
      B.sign p.residual j t • (R.selfMap p p.flipAll c).toLinearMap := by
    rw [h.flip_class p]
    apply LinearMap.ext
    intro v
    exact (A.add j _ _ v).trans ((A.residual j t _).trans
      (congrArg (fun T => B.sign p.residual j t • T v) (congrArg DFunLike.coe (hm j p.flipAll))))
  rw [e,BaseChange.twistedDistribution_smul,LinearMap.smul_apply,smul_eq_mul]

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
