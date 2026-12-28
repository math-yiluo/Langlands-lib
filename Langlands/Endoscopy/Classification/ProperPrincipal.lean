import Langlands.Endoscopy.Classification.ProperCriterion
import Langlands.Endoscopy.Classification.ResidualPrincipalAction
import Langlands.Endoscopy.Classification.OriginChart

/-! # Principal transfer for a common marked packet by parabolic descent -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection HarmonicAnalysis SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}

namespace ProperInduction.OriginChart
open private trace_descend from Langlands.Endoscopy.Classification.OriginChart
variable {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.OriginChart T P)
attribute [local instance] haar

abbrev outside : LocalGroup.{g} where
  X := p.GLProduct T
  haar := C.dg
  identity := ⊤

abbrev inducingCharacter := Character.distribution C.dg (p.glModel T) (p.glModel_admissible T)

/-- Evaluate the ordinary constant term against the actual inducing character. -/
abbrev fullResidual := C.coords.descend C.inducingCharacter

theorem supported {s : A (B.P p.residual).I} {f : B.S.Test (B.P x).group}
    (hf : B.S.Support (B.P x) (pad p.keep s) f) :
    B.S.Support (B.P p.residual) s (C.fullResidual f) := by
  intro he
  have hg := hf (p.residual_kind.symm.trans he)
  have hx : pad p.keep s ∈ (B.P x).family.plus ↔ s ∈ (B.P p.residual).family.plus := by
    change (B.P x).family.det _ = 0 ↔ (B.P p.residual).family.det _ = 0
    rw [p.alignment.det]
  exact ⟨fun h z hz => C.coords.descend_zero C.components _ f z fun y hy =>
    hg.1 (hx.mpr h) y (mt hy.mp hz),fun h z hz => C.coords.descend_zero C.components _ f z
      fun y hy => hg.2 (mt hx.mp h) y (hy.mpr hz)⟩

section
variable [SecondCountableTopology (B.group p.residual).X]

theorem trace_full (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (c : p.Class) (ha : IsAdmissible (p.ind T P c)) (f : B.S.Test (B.P x).group) :
    Character.distribution (B.group x).haar (p.ind T P c) ha f =
      (B.group p.residual).theta c.val (C.fullResidual f) := by
  have e := trace_descend.{g,r} (L := B.group x) (H := B.group p.residual) (G := p.GLProduct T)
    (Q := P) C.dg C.coords (p.glModel T) ((B.group p.residual).model c.val).representation
    (p.glModel_admissible T) c.val.property (p.inducing_admissible T c) f
  exact (C.coords.trace (ρ := p.inducing T c) ord (p.inducing_admissible T c) f ha).trans e

/-- Only residual classes in the packet enter. -/
theorem action_pad (M : B.ComponentAction x p.residual p.keep (p.ind T P))
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (s : A (B.P p.residual).I) (f : B.S.Test (B.P x).group) :
    M.value (pad p.keep s) f =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s (C.fullResidual f) := by
  have es : (B.P x).family.centralRelations.mkQ (pad p.keep s + (B.P x).sArthur) =
      (B.P x).family.centralRelations.mkQ (pad p.keep (s + (B.P p.residual).sArthur)) := by
    rw [map_add, map_add, map_add, p.alignment.shift]
  unfold ComponentAction.value ECR.Spectrum.distribution
  rw [p.residual_kind]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := (B.packet p.residual).toSupport j
  let z := s + (B.P p.residual).sArthur
  have e : (M.act j ((B.P x).family.centralRelations.mkQ (pad p.keep s + (B.P x).sArthur))).toLinearMap =
      B.sign p.residual j z • (1 : Module.End ℂ _) := by
    rw [es]
    exact LinearMap.ext fun v => M.residual j z v
  dsimp only
  rw [e, BaseChange.twistedDistribution_smul, BaseChange.twistedDistribution_one,
    LinearMap.smul_apply, smul_eq_mul]
  exact congrArg (B.sign p.residual j z * ·) (C.trace_full ord c (M.adm c) f)

end

/-- The row used for slicing can be any distribution on the GL product. -/
def slice (O : Distribution (p.GLProduct T)) (h : B.S.ConnectedTest (B.P x).group) :
    B.S.ConnectedTest (B.P p.residual).group :=
  ⟨C.coords.descend O h.val,fun z hz => C.coords.descend_zero C.components O h.val z
    fun y e => h.property y (mt e.mp hz)⟩

variable [SecondCountableTopology (D.gl x).glGroup.X]
    [SecondCountableTopology (D.gl p.residual).glGroup.X]

/-- Choose the detecting family separately for each pair of matching tests. -/
structure PrincipalRows (C : p.OriginChart T P) (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    [SecondCountableTopology (D.gl x).glGroup.X]
    [SecondCountableTopology (D.gl p.residual).glGroup.X] where
  cycle : (D.gl x).Cycle (D.gl p.residual) C.outside (p.glModel T)
  rows : ∀ (b : SchwartzBruhat (D.gl x).glGroup.X) (h : B.S.ConnectedTest (B.P x).group),
    (D.L x).matching (D.L x).principal b h →
    ∃ (E : PrincipalData.Cycle.Expansion C.outside (D.gl p.residual).glGroup)
      (I : Type g) (O : I → Distribution (p.GLProduct T)),
      cycle.constant b = E.test ∧ Detected O C.inducingCharacter ∧ ∀ j,
        (D.L p.residual).matching (D.L p.residual).principal
          (show SchwartzBruhat (D.gl p.residual).glGroup.X from
            Distribution.partialApplyFst (O j) E.contract) (C.slice (O j) h)

variable {C}

theorem PrincipalRows.residual (H : C.PrincipalRows D)
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r}) (hy : D.ECR1 p.residual)
    (b : SchwartzBruhat (D.gl x).glGroup.X) (h : B.S.ConnectedTest (B.P x).group)
    (hm : (D.L x).matching (D.L x).principal b h) :
    (D.L x).extendedTheta b =
      B.S.distribution (B.P p.residual) (B.packet p.residual) 0 (C.fullResidual h.val) := by
  obtain ⟨E,I,O,he,det,hr⟩ := H.rows b h hm
  let U := (D.gl p.residual).character
  let V := B.occurrenceForm p.residual 0
  let k := C.coords.constant h.val
  have eq : Distribution.tensor C.inducingCharacter U E.contract =
      Distribution.tensor C.inducingCharacter V k := by
    rw [Distribution.tensor_apply, Distribution.tensor_apply, ← sub_eq_zero, ← map_sub]
    apply det
    intro j
    rw [map_sub, ← Distribution.tensor_apply, ← Distribution.tensor_apply,
      Distribution.tensor_fubini, Distribution.tensor_fubini, sub_eq_zero]
    exact (hy _ _ (hr j)).trans (B.occurrenceForm_apply p.residual 0 (C.slice (O j) h).val).symm
  have et := H.cycle.trace ind (p.glModel_admissible T) b 1 E (by rw [one_smul, he])
  rw [one_mul] at et
  refine et.trans (eq.trans ?_)
  rw [Distribution.tensor_fubini]
  exact B.occurrenceForm_apply p.residual 0 (C.fullResidual h.val)

end ProperInduction.OriginChart

namespace Transfers.Operators.ProperModel
variable {R : D.Operators} {p : B.Presentation x} (hp : 0 < p.t)
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper hp).gl j))).X]
    [SecondCountableTopology (B.group (p.proper hp).residual).X]
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}
    (M : R.ProperModel.{u,v,w,i,g,r,o,a} x Q)
include M

theorem padded (C : (p.proper hp).OriginChart R.linear (R.model p))
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (s : A (B.P p.residual).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) Q (pad p.keep s) f =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s (C.fullResidual f) := by
  obtain ⟨A,d,_,_,ha⟩ := (M.compare p hp).1
  exact (distribution_of_matches (B := B) ha (pad p.keep s) f).trans
    ((d.distribution (pad p.keep s) f).trans
      (C.action_pad (p := p.proper hp) (T := R.linear) (P := R.model p) A ord s f))

theorem principal [SecondCountableTopology (D.gl x).glGroup.X]
    [SecondCountableTopology (D.gl (p.proper hp).residual).glGroup.X]
    {C : (p.proper hp).OriginChart R.linear (R.model p)} (H : C.PrincipalRows D)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r}) (hy : D.ECR1 p.residual) :
    ECR.ECR1Statement Q (D.L x) := by
  intro b h hm
  have e := padded.{u,v,w,i,g,r,o,a} hp M C ord 0 h.val
  rw [map_zero] at e
  exact (H.residual ind hy b h hm).trans e.symm

end Transfers.Operators.ProperModel
end Langlands.Endoscopy.Classification.PacketTable
