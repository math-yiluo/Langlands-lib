import Langlands.Endoscopy.Classification.OrbitInvolution
import Langlands.Endoscopy.Classification.SingleRow
import Langlands.Endoscopy.Classification.CharacterProbe

/-! # One scalar trace for the determinant action -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open ECR.Spectrum ECR.Spectrum.DetTwist Packet Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a b
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {C : B.CharacterLevel x}
    {d : B.S.DetTwist (B.P x).group} {s : A (B.P x).I}
    {H : Type b} [AddCommGroup H] {q : H →+ (B.P x).family.Full}

/-- The single distribution evaluation for a choice of sign and test. -/
def CharacterLevel.Probe.ZeroAt {c : ZMod 2} (P : C.Probe c) (s : A (B.P x).I) : Prop :=
  B.S.distribution (B.P x) (B.packet x) (s + (B.P x).sArthur) P.test.val = 0

namespace CharacterLevel.Probe
variable (P : C.Probe ((B.P x).family.det s + 1))

theorem action_iff (hc : (B.packet x).ConstantOnFibers) (reg : (B.group x).haar.Regular)
    (cover : Covers (B.P x) s) :
    Nonempty (B.Action x d) ↔ d.ConnectedAgreement (B.packet x) ∧ P.ZeroAt s := by
  obtain ⟨indep,split,_⟩ := Tempered.residualSpectrum B x reg
  rw [ZeroAt,P.distribution_iff]
  exact action_iff_row hc indep split cover

theorem orthogonal_iff (d : B.S.DetTwist (B.P x).group) (hc : (B.packet x).ConstantOnFibers)
    (reg : (B.group x).haar.Regular) (hz : (B.P x).family.det (z _) = 0)
    (cover : Covers (B.P x) s) :
    C.Orthogonal ↔ d.ConnectedAgreement (B.packet x) ∧ P.ZeroAt s := by
  rw [← P.action_iff hc reg cover, C.orthogonal_iff]
  obtain ⟨indep,split,_⟩ := Tempered.residualSpectrum B x reg
  exact ⟨fun h => (d.fiberTransport_of_generators indep split hz hc h).action,
    fun ⟨a⟩ => a.generators⟩

end CharacterLevel.Probe

namespace OrbitFibres
variable (F : OrbitFibres (B.packet x) d q)
include F

theorem connectedAgreement (hc : (B.packet x).ConstantOnFibers) :
    d.ConnectedAgreement (B.packet x) := by
  intro j k hk t ht
  rw [hc _ _ (hk.trans (F.label_mate j).symm),F.even_weight j t ht]

theorem separates_iff_probe (P : C.Probe ((B.P x).family.det s + 1))
    (hc : (B.packet x).ConstantOnFibers) (reg : (B.group x).haar.Regular)
    (cover : Covers (B.P x) s) : F.Separates ↔ P.ZeroAt s := by
  constructor
  · intro h
    exact ((P.action_iff (d := d) hc reg cover).mp ⟨F.action h⟩).2
  intro h
  obtain ⟨a⟩ := (P.action_iff hc reg cover).mpr ⟨F.connectedAgreement hc,h⟩
  exact F.separates_of_action hc a

end OrbitFibres

namespace Transfers.Operators.WholeModel
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}
open private value_eq_trace from Langlands.Endoscopy.Classification.OperatorTests
open private shift_letter from Langlands.Endoscopy.Classification.CharacterLevels

theorem zeroAt_iff (m : R.WholeModel x) (P : C.Probe ((B.P x).family.det s + 1)) :
    P.ZeroAt s ↔ R.traceSum (whole B x) ((whole B x).residualLetter s) P.test.val = 0 := by
  have hn : (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  rw [CharacterLevel.Probe.ZeroAt,← m.value,shift_letter,value_eq_trace,mul_eq_zero,or_iff_right hn]

/-- A single trace of integrated operators in the identity presentation. -/
theorem generators_iff_trace (m : R.WholeModel x) (d : B.S.DetTwist (B.P x).group)
    (P : C.Probe ((B.P x).family.det s + 1)) (reg : (B.group x).haar.Regular)
    (hz : (B.P x).family.det (z _) = 0) (cover : Covers (B.P x) s) :
    R.GeneratorTests (whole B x) ↔ d.ConnectedAgreement (B.packet x) ∧
      R.traceSum (whole B x) ((whole B x).residualLetter s) P.test.val = 0 := by
  rw [m.generatorTests_iff_orthogonal C,P.orthogonal_iff d m.constantOnFibers reg hz cover,
    m.zeroAt_iff P]

end Transfers.Operators.WholeModel
end Langlands.Endoscopy.Classification.PacketTable
