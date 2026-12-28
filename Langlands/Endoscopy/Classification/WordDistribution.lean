import Langlands.Endoscopy.Classification.WordLaws
import Langlands.Representation.Character.WeightedTest

/-! # The word distribution and the value of empty presentations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Packet.BlockProjection HarmonicAnalysis Langlands.Induction
open scoped Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} (R : D.Operators)

/-- Sum the twisted characters over occurrences before evaluating on a test. -/
def wordDistribution (p : B.Presentation x) (z : p.Word) : Distribution (B.group x).X :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ •
    ∑ j : (B.packet p.residual).Occ,
      let c := (B.packet p.residual).toSupport j
      BaseChange.twistedDistribution (B.group x).haar (R.ind p c) (R.adm p c)
        (R.selfMap p z c).toLinearMap

theorem wordDistribution_apply (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group) :
    R.wordDistribution p z f = R.value p z f := by
  simp only [wordDistribution, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, value]

private theorem pad_same (e' : (B.P x).I ↪ (B.P x).I)
    (he : ∀ j, (B.P x).block (e' j) = (B.P x).block j) (s : A (B.P x).I) :
    (B.P x).family.centralRelations.mkQ (pad e' s) = (B.P x).family.centralRelations.mkQ s := by
  have hs : (∑ j, s j • e j) = s := by
    funext j
    simp [Finset.sum_apply, e]
  change (B.P x).family.centralRelations.mkQ (∑ j, s j • e (e' j)) = _
  refine Eq.trans ?_ (congrArg (B.P x).family.centralRelations.mkQ hs)
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul]
  exact congrArg (s j • ·) ((B.P x).family.gen_eq (i := e' j) (j := j) (he j))

variable {R} {p : B.Presentation x}

set_option maxHeartbeats 800000 in
theorem ActionLaws.empty_scalar (h : R.ActionLaws p) (ht : p.t = 0) (z : p.Word)
    (j : (B.packet p.residual).Occ) :
    (R.selfMap p z ((B.packet p.residual).toSupport j)).toLinearMap =
      B.sign p.residual j z.s₀ • (1 : Module.End ℂ _) := by
  have hempty : IsEmpty (Fin p.t) := by rw [ht]; infer_instance
  have hw : p.word z = p.residualGen
      (Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ z.s₀)) := by
    refine Prod.ext rfl ?_
    exact Presentation.Weyl.ext (funext fun j => isEmptyElim j) (Equiv.ext fun j => isEmptyElim j)
  refine (congrArg (R.pairedOp p ((B.packet p.residual).toSupport j)) hw).trans ?_
  exact LinearMap.ext (h.residual j z.s₀)

private theorem scalar_trace (L : LocalGroup.{g}) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ L.X V) (ha : IsAdmissible ρ) (c : L.Irr.{g,max g r})
    (E : ((L.model c).representation).Equiv ρ) (S : Module.End ℂ V) (b : ℂ)
    (hs : S = b • (1 : Module.End ℂ V)) (f : SchwartzBruhat L.X) :
    BaseChange.twistedDistribution L.haar ρ ha S f = b * L.theta c f := by
  rw [hs, BaseChange.twistedDistribution_smul,
    BaseChange.twistedDistribution_one, LinearMap.smul_apply, smul_eq_mul]
  exact congrArg (b * ·) (LinearMap.congr_fun
    (Character.distribution_eq_of_equiv L.haar ha c.property E.symm) f)

set_option maxHeartbeats 2400000 in
/-- Even if an empty presentation permutes the good places, its word acts with
exactly the packet pairing evaluated at the word component. -/
theorem EmptyGeometry.value (h : R.EmptyGeometry x) (ht : p.t = 0) (a : R.ActionLaws p)
    (z : p.Word) (f : B.S.Test (B.P x).group) :
    R.value p z f = B.S.distribution (B.P x) (B.packet x) (p.component z + (B.P x).sArthur) f := by
  have hr := p.empty ht
  rcases p with ⟨y,same,t,gl,sd,bal,bd,emp,blocks,places,keeps,inserts⟩
  change t = 0 at ht
  change y = x at hr
  subst t y
  let p : B.Presentation x := ⟨x,same,0,gl,sd,bal,bd,emp,blocks,places,keeps,inserts⟩
  have H : (R.model p).IsIdentity := h p rfl
  let U := fun j : Fin p.t => (R.linear.group (B.C.dim (p.gl j))).model (R.linear.rep (p.gl j))
  let σ := FiniteTensor.external fun j => (U j).representation
  have : IsEmpty (Fin p.t) := ⟨fun j => Fin.elim0 j⟩
  let e := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun j => U j) (Fin p.t)
  have hc : p.component z = pad p.keep z.s₀ := by
    rw [Presentation.component, Finset.sum_of_isEmpty, add_zero]
  have hs : (B.P x).family.centralRelations.mkQ (p.component z) =
      (B.P x).family.centralRelations.mkQ z.s₀ := by
    rw [hc]
    exact pad_same (B := B) (x := x) p.keep p.keeps z.s₀
  change R.value p z f = B.S.distribution _ _ (p.component z + (B.P x).sArthur) f
  rw [Operators.value, ECR.Spectrum.distribution, add_assoc,
    show (B.P x).sArthur + (B.P x).sArthur = 0 by funext j; exact CharTwo.add_self_eq_zero _,
    add_zero, hs]
  refine congrArg ((↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := (B.packet x).toSupport j
  let ρ := (B.group x).model c.val
  let E := (H.evaluation σ e ρ.representation ρ.isSmooth).1.some
  have ha : R.ActionLaws p := a
  exact scalar_trace (B.group x) (R.ind p c) (R.adm p c) c.val E
    (R.selfMap p z c).toLinearMap (B.sign x j z.s₀)
    (ActionLaws.empty_scalar.{u,v,w,i,g,r,o,a} ha rfl z j) f

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
