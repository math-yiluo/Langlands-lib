import Langlands.Endoscopy.Tempered.InducedStageStatement
import Langlands.Endoscopy.Tempered.ResidualSpectrumStatement
import Langlands.Endoscopy.Classification.GeneralStep

/-! # Determinant action on an induced packet before transfer -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x)

/-- The character of the component quotient corresponding to the determinant. -/
def detCharacter (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (hz : (B.P x).family.det (z _) = 0) : AddChar (B.P x).family.Full ℂ :=
  parityCharacter.compAddMonoidHom ((B.P x).family.evenDet hz).toAddMonoidHom

/-- A twisted equivalence has the determinant sign at this normalizer element. -/
def DetCovariant (χ : (B.group x).X →* ℂˣ) (hz : (B.P x).family.det (z _) = 0)
    {c d : q.Class} (E : (twist χ (R.ind q c)).Equiv (R.ind q d)) (n : q.Normalizer) : Prop :=
  ∀ v, R.pairedOp q d n (E v) =
    detCharacter B x hz (q.componentHom n).toAdd • E (R.pairedOp q c n v)

/-- Equivariance is required only on the residual generators and good
reflections. No target labels or summands occur in this condition. -/
def DeterminantTransport (χ : (B.group x).X →* ℂˣ) (hz : (B.P x).family.det (z _) = 0) : Prop :=
  ∀ c : q.Class, ∃ (d : q.Class) (E : (twist χ (R.ind q c)).Equiv (R.ind q d)),
    (∀ k, DetCovariant R q χ hz E
      (q.residualGen (Multiplicative.ofAdd ((B.P q.residual).family.gen k)))) ∧
    ∀ j, B.C.goodType (B.P x).group (q.gl j) → DetCovariant R q χ hz E (q.reflGen j)

end InducedLabels
open InducedLabels

/-- Induction before any endoscopic identity at the target rank. -/
def InducedDeterminantStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (q : B.Presentation x) (N : q.Counts),
    B.Presents x → x.G.Tempered x.ψ → (B.packet q.residual).MultiplicityFree →
    B.TemperedMembers q.residual → N.MultiplicityFree → N.Disjoint → R.Splitting q N →
    Laws R q → Assigned R q N → PreservesTempered R q →
    B.Paired x ∧ (B.packet x).MultiplicityFree ∧ B.TemperedMembers x ∧
    Labels R q N (B.packet x).pairing ∧
    (B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular →
      ∀ (χ : (B.group x).X →* ℂˣ) (hz : (B.P x).family.det (z _) = 0),
        (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) →
        DeterminantTransport R q χ hz → B.Independent x ∧
          B.S.ComponentTests (B.P x).group ∧ B.EvenAction x)

end Langlands.Endoscopy.Tempered
