import Langlands.Endoscopy.Classification.ProperGeneration
import Langlands.Endoscopy.Classification.WordDistribution

/-! # Comparing proper inductions before the endoscopic transfer calculation -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p q : B.Presentation x}

/-- Choose one word over each element of the full component quotient. -/
def Presentation.classWord (p : B.Presentation x) (b : (B.P x).family.Full) : p.Word :=
  (p.word_lifts b).choose

theorem Presentation.classWord_spec (p : B.Presentation x) (b : (B.P x).family.Full) :
    (B.P x).family.centralRelations.mkQ (p.component (p.classWord b)) = b :=
  (p.word_lifts b).choose_spec

namespace Transfers.Operators

def sectionValue (R : D.Operators) (p : B.Presentation x) (b : (B.P x).family.Full) :
    B.S.Test (B.P x).group → ℂ := R.value p (p.classWord b)

theorem Descent.sectionValue_eq (h : R.Descent p) (b : (B.P x).family.Full) (w : p.Word)
    (hw : (B.P x).family.centralRelations.mkQ (p.component w) = b) :
    R.sectionValue p b = R.value p w := by
  have he : p.componentHom (p.word (p.classWord b)) = p.componentHom (p.word w) := by
    rw [p.componentHom_word,p.componentHom_word,p.classWord_spec,hw]
  funext f
  unfold sectionValue value
  simp_rw [selfMap_eq_pairedOp,fun c => h.constant c _ _ he]

/-- Only one pair of words over each class is compared. Use the component
prescribed by its determinant in the even orthogonal case. -/
def SectionsAgree (R : D.Operators) (p q : B.Presentation x) : Prop :=
  ∀ b f, B.S.Support (B.P x) (q.component (q.classWord b)) f →
    R.sectionValue p b f = R.sectionValue q b f

end Transfers.Operators
end

namespace Transfers.Operators
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p q : B.Presentation x}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}

theorem SectionsAgree.traces (agree : R.SectionsAgree p q) (ht : 0 < q.t)
    (laws : R.ActionLaws q) (ker : R.KernelTraces q)
    (pairs : B.C.kind (B.P x).group = .evenO → R.SignedPairs q) :
    R.ProperTraces.{u,v,w,i,g,r,o,a} q (R.sectionValue p) := by
  refine ⟨ht,laws,pairs,?_⟩
  intro w f hf
  let b := (B.P x).family.centralRelations.mkQ (q.component w)
  have hs := (B.S.support_shift _ _ _).mp hf
  refine Eq.trans (congrFun ((laws.descent ker).sectionValue_eq b w rfl).symm f) (agree b f ?_).symm
  intro he
  obtain ⟨_,hz,_⟩ := pairs he
  have e : (B.P x).family.det (q.component (q.classWord b)) = (B.P x).family.det (q.component w) :=
    congrArg ((B.P x).family.evenDet hz) (q.classWord_spec b)
  have iff : q.component (q.classWord b) ∈ (B.P x).family.plus ↔
      q.component w ∈ (B.P x).family.plus := by
    change (B.P x).family.det _ = 0 ↔ (B.P x).family.det _ = 0
    rw [e]
  rw [iff]
  exact hs he

/-- A common marked packet before imposing any identity on transfer pairs. -/
structure ProperModel (R : D.Operators) (x : Key K)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)) : Prop where
  unitary : ∀ j, (B.group x).Unitary (Q.label j)
  compare : ∀ p : B.Presentation x, 0 < p.t →
    (∃ (M : R.ActionAt p) (d : M.Marking), R.Models p M ∧ d.Restricts ∧
      d.packet.Matches Q (Equiv.refl _) (AddEquiv.refl _)) ∧
    ∀ (w : p.Word) f, B.S.distribution (B.P x) Q (p.component w + (B.P x).sArthur) f =
      R.value p w f

namespace ProperModel

theorem exists_of_sections (ht : 0 < p.t)
    (gen : ∀ c : p.Class, Module.Finite (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule)
    (laws : ∀ q : B.Presentation x, 0 < q.t → R.ActionLaws q)
    (pairs : B.C.kind (B.P x).group = .evenO → ∀ q : B.Presentation x, 0 < q.t → R.SignedPairs q)
    (unit : ∀ q : B.Presentation x, 0 < q.t → ∀ c : q.Class, IsUnitarizable (R.ind q c))
    (ker : ∀ q : B.Presentation x, 0 < q.t → R.KernelTraces q)
    (agree : ∀ q : B.Presentation x, 0 < q.t → R.SectionsAgree p q) :
    ∃ Q, R.ProperModel.{u,v,w,i,g,r,o,a} x Q ∧
      B.PacketValues x (B.shiftedValues x (R.sectionValue p)) Q := by
  have T := fun (q : B.Presentation x) (hq : 0 < q.t) =>
    SectionsAgree.traces.{u,v,w,i,g,r,o,a} (agree q hq) hq (laws q hq) (ker q hq) (fun he => pairs he q hq)
  obtain ⟨Q,hQ⟩ := (ProperTraces.exists_iff.{u,v,w,i,g,r,o,a} (T p ht) (unit p ht)).mpr gen
  exact ⟨Q,⟨ProperTraces.packet_unitary.{u,v,w,i,g,r,o,a} (T p ht) (unit p ht) hQ,
    fun q hq => ProperTraces.compare.{u,v,w,i,g,r,o,a} (T q hq) (unit q hq) hQ⟩,hQ⟩

variable (M : R.ProperModel.{u,v,w,i,g,r,o,a} x Q)
include M

theorem distribution (ht : 0 < p.t) (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) Q s f = B.shiftedValues x (R.sectionValue p) s f := by
  let b := (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)
  have a : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  have eq := (M.compare p ht).2 (p.classWord b) f
  simp only [ECR.Spectrum.distribution,add_assoc,a,add_zero,p.classWord_spec] at eq
  exact eq

theorem unique (ht : 0 < p.t) {Q' : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}
    (M' : R.ProperModel.{u,v,w,i,g,r,o,a} x Q') : Q.Matches Q' (Equiv.refl _) (AddEquiv.refl _) := by
  apply (packetDetermination B x Q Q').1.mp
  exact fun s f => (distribution.{u,v,w,i,g,r,o,a} M ht s f).trans
    (distribution.{u,v,w,i,g,r,o,a} M' ht s f).symm

theorem kernel (ht : 0 < p.t) : R.KernelTraces p := by
  intro U hU _ w w' hw hw'
  have same (v : p.Word) (hv : p.componentHom (p.word v) = 1) :
      (B.P x).family.centralRelations.mkQ (p.component v) = 0 := by
    rw [p.componentHom_word] at hv
    exact congrArg Multiplicative.toAdd hv
  have a : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  rw [← (M.compare p ht).2,← (M.compare p ht).2]
  simp only [ECR.Spectrum.distribution,add_assoc,a,add_zero,same w hw,same w' (by rw [hw',map_one])]

theorem agree (ht : 0 < p.t) (hu : 0 < q.t) : R.SectionsAgree p q := by
  intro b f _
  have a : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  unfold sectionValue
  rw [← (M.compare p ht).2,← (M.compare q hu).2]
  simp only [ECR.Spectrum.distribution,add_assoc,a,add_zero,Presentation.classWord_spec]

end ProperModel
end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
