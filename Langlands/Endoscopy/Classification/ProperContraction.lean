import Langlands.Endoscopy.Classification.ProperOrdered

/-! # Contractions at the keys of the ordered factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection HarmonicAnalysis SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x y : Key K}

namespace ProperInduction.OriginChart
variable {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    [SecondCountableTopology (B.group p.residual).X]
    (C : p.OriginChart T P)

/-- With a decomposition of the induction at the fixed table, restriction
of its characters suffices on all padded elements. -/
theorem assigned_pad (d : p.Decomposition T P) (hd : d.Assigned)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (s : A (B.P p.residual).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) (B.packet x) (pad p.keep s) f =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s (C.fullResidual f) := by
  rw [distribution_of_matches (B := B) hd]
  have es : (B.P x).family.centralRelations.mkQ (pad p.keep s + (B.P x).sArthur) =
      (B.P x).family.centralRelations.mkQ (pad p.keep (s + (B.P p.residual).sArthur)) := by
    rw [map_add,map_add,map_add,p.shift]
  unfold ECR.Spectrum.distribution
  rw [p.residual_kind,es]
  congr 1
  unfold Decomposition.packet
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := (B.packet p.residual).toSupport j
  let t := s + (B.P p.residual).sArthur
  change (∑ b : d.summand c.val, d.character j b
    ((B.P x).family.centralRelations.mkQ (pad p.keep t)) * (B.group x).theta (d.label c.val b) f) =
    B.sign p.residual j t * (B.group p.residual).theta c.val (C.fullResidual f)
  refine Eq.trans (b := ∑ b : d.summand c.val,
      B.sign p.residual j t * (B.group x).theta (d.label c.val b) f)
    (Finset.sum_congr rfl fun b _ => congrArg (· * (B.group x).theta (d.label c.val b) f)
      (d.restricts j b t)) ?_
  rw [← Finset.mul_sum]
  have ha := p.ind_admissible T P C.coords.compact c
  have e := Summands.trace_scalar (B.group x) (d.splitting c) ha (fun b => (d.label c.val b).property)
    LinearMap.id (fun _ => 1) (fun _ _ => (one_smul ℂ _).symm) f
  simp only [one_mul] at e
  exact congrArg (B.sign p.residual j t * ·) (e.symm.trans (C.trace_full ord c ha f))

end ProperInduction.OriginChart

/-- An ordinary induction on a single factor. The GL blocks on this factor
belong to its twisted parameter. -/
structure FactorStep (B : PacketTable.{u,v,w,i,g,max g r,o} K) (x y : Key K) where
  p : B.ProperInduction x
  lower : y = p.residual
  T : B.GeneralLinear
  P : ParabolicModel (B.group x).X (p.Levi T)
  [nonarch : NonarchimedeanGroup (B.group x).X]
  [countable : SecondCountableTopology (B.group x).X]
  [gl : ∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
  [residual : SecondCountableTopology (B.group p.residual).X]
  chart : p.OriginChart T P
  assigned : ∃ d : p.Decomposition T P, d.Assigned

namespace Side
variable {U V : Multiset B.C.Block} (H : B.Side x U) (L : B.Side y V)

abbrev test := B.S.ConnectedTest H.factor.param.group

abbrev value (h : H.test) :=
  B.S.connectedValue H.factor.param (H.eq ▸ B.packet H.key) h

theorem value_atKey {z : Key K} (e : H.key = z) (h : H.test) :
    H.value h = B.S.connectedValue (B.P z) (B.packet z) (H.atKey e h) := by
  subst z
  have aux {Q : ECR.Parameter.{u,v,w,i} B.C} (he : B.P H.key = Q)
      (t : B.S.ConnectedTest Q.group) :
      B.S.connectedValue Q (he ▸ B.packet H.key) t =
      B.S.connectedValue (B.P H.key) (B.packet H.key) (congrArg ECR.Parameter.group he.symm ▸ t) := by
    subst Q
    rfl
  exact aux H.eq h

/-- Transport on an unchanged factor. -/
def carry (e : L.key = H.key) (h : H.test) : L.test := L.fromKey e (H.atKey rfl h)

theorem carry_value (e : L.key = H.key) (h : H.test) : H.value h = L.value (H.carry L e h) := by
  rw [H.value_atKey rfl,L.value_atKey e,carry,L.atKey_fromKey]

/-- Transport through the chart on the factor whose degree drops. -/
def contract (A : FactorStep.{u,v,w,i,g,r,o} B H.key L.key) (h : H.test) : L.test :=
  letI := A.nonarch
  letI := A.countable
  letI := A.gl
  L.fromKey A.lower (A.chart.slice A.chart.inducingCharacter (H.atKey rfl h))

theorem contract_value (A : FactorStep.{u,v,w,i,g,r,o} B H.key L.key)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) (h : H.test) :
    H.value h = L.value (H.contract L A h) := by
  let := A.nonarch
  let := A.countable
  let := A.gl
  let := A.residual
  rw [H.value_atKey rfl,L.value_atKey A.lower,contract,L.atKey_fromKey]
  obtain ⟨d,hd⟩ := A.assigned
  have he := ProperInduction.OriginChart.assigned_pad.{u,v,w,i,g,r,o} A.chart d hd ord 0
    (H.atKey rfl h).val
  rw [map_zero] at he
  exact he

end Side
end Langlands.Endoscopy.Classification.PacketTable
