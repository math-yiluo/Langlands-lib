import Langlands.Endoscopy.Classification.ResidualComparison
import Langlands.Endoscopy.Classification.PacketDeterminationProof

/-! # Constructing the residual packet and comparing its choices -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer Transfers ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o a l b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace Transfers
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {Q Q' : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)}

/-- Test a proposed packet against fixed ordered factor data. -/
structure OrderedCharacter (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)) : Prop where
  transfer : ∀ s f, B.S.Support (B.P x) s f →
    ∃ (n : ℕ) (h : Fin n → (D.E x s).Tests), MatchesSum (D.E x s) f h
  ordered : ∀ s f, B.S.Support (B.P x) s f → ∀ (n : ℕ) (h : Fin n → (D.E x s).Tests),
    MatchesSum (D.E x s) f h → ∑ j, (D.E x s).value (h j) = B.S.distribution (B.P x) Q s f
  even : B.C.kind (B.P x).group = .evenO → ∀ s f,
    B.S.OnComponent ((B.P x).family.det s + 1) f → B.S.distribution (B.P x) Q s f = 0

open private split_value from Langlands.Endoscopy.Classification.ResidualDeterminant

/-- Independence uses common transfer data, without prescribing the packet at the top. -/
theorem OrderedCharacter.matches [SecondCountableTopology (B.group x).X]
    (h : D.OrderedCharacter x Q) (k : D.OrderedCharacter x Q') :
    Q.Matches Q' (Equiv.refl _) (AddEquiv.refl _) := by
  apply (packetDetermination B x Q Q').1.mp
  intro s f
  have same (t) (ht : B.S.Support (B.P x) s t) :
      B.S.distribution (B.P x) Q s t = B.S.distribution (B.P x) Q' s t := by
    obtain ⟨n,v,hv⟩ := h.transfer s t ht
    exact (h.ordered s t ht n v hv).symm.trans (k.ordered s t ht n v hv)
  by_cases he : B.C.kind (B.P x).group = .evenO
  · obtain ⟨_,ht,_⟩ := Tempered.residualSpectrum B x (by infer_instance)
    obtain ⟨f₁,f₂,h₁,h₂,hf⟩ := ht.split ((B.P x).family.det s) f
    rw [split_value Q s f f₁ f₂ hf,split_value Q' s f f₁ f₂ hf,
      same f₁ (B.S.support_of_component h₁),h.even he s f₂ h₂,k.even he s f₂ h₂]
  exact same f (fun e => (he e).elim)

end Transfers

namespace ProperInduction.MatrixChart
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    [SecondCountableTopology (B.group p.residual).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (hu : ∀ c : p.Class, IsUnitarizable (p.ind T P c))

/-- Choose an actual splitting of the induction with the computed matrix of classes. -/
def splitting : p.Unmarked T P C.matrix :=
  ((C.compatible ord).inductionTrace ord).unmarked_of_unitary hu |>.some

/-- Extend the residual characters and retain all summand occurrences. -/
def induced (h : p.Covered) : p.Decomposition T P :=
  h.decomposition (C.splitting ord hu)

theorem induced_unitary (h : p.Covered) (ha : (C.induced ord hu h).Assigned) :
    B.UnitaryMembers x := by
  let d := C.induced ord hu h
  obtain ⟨m,hm,_⟩ := ha
  intro k
  obtain ⟨n,rfl⟩ := m.surjective k
  rw [hm]
  let c := (B.packet p.residual).toSupport n.1
  exact (hu c).of_injective ((d.splitting c).inc n.2)
    (Function.LeftInverse.injective (g := (d.splitting c).proj n.2) ((d.splitting c).retract n.2))

theorem induced_value (h : p.NoGood) (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) (C.induced ord hu h.covered).packet s f = C.residualValue s f := by
  have adm : ∀ c : p.Class, IsAdmissible (p.ind T P c) :=
    fun c => P.admissible_ind C.coords.compact (p.inducing_admissible T c)
  let U := C.splitting ord hu
  let M := Covered.action.{u,v,w,i,g,max g r,o} (p := p) (T := T) (P := P) h.covered U adm
  let d := Covered.marking.{u,v,w,i,g,max g r,o} (p := p) (T := T) (P := P) h.covered U adm
  have e := action_pad.{u,v,w,i,g,r,o,l} M C ord (project p.keep s) f
  rw [h.pad_project] at e
  exact (d.distribution s f).trans e

variable {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})

include ind in
/-- This principal step does not use ordered descent or the principal relation at the target. -/
theorem induced_first (h : p.NoGood) (A : C.PrincipalContraction D) (hy : D.ECR1 p.residual)
    (ha : (C.induced ord hu h.covered).Assigned) : D.ECR1 x := by
  intro b f hm
  have e := (distribution_of_matches (B := B) ha 0 f.val).trans (C.induced_value ord hu h 0 f.val)
  rw [residualValue,map_zero] at e
  exact (A.residual ind hy b f hm).trans e.symm

include ind in
/-- Compare the constructed packet for the common ordered factor data, before assignment. -/
theorem induced_ordered [∀ z, Small.{a} (D.L z).Coset]
    (H : C.Comparison.{u,v,w,i,g,r,o,a,l,b,c,d} D) (h₂ : D.ECR2 p.residual)
    (hy : B.DetSupport p.residual) : D.OrderedCharacter x (C.induced ord hu H.noGood.covered).packet := by
  refine ⟨H.transfer,?_,?_⟩
  · intro s f hf n v hv
    exact (H.second ind h₂ s f hf n v hv).trans (C.induced_value ord hu H.noGood s f).symm
  · intro he s f hf
    exact (C.induced_value ord hu H.noGood s f).trans (H.even hy he s f hf)

end ProperInduction.MatrixChart
end Langlands.Endoscopy.Classification.PacketTable
