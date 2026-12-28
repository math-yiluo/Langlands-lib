import Langlands.Endoscopy.Classification.MarkParity
import Langlands.Endoscopy.Classification.WordReflection
import Langlands.Endoscopy.Classification.CharacterLevels

/-! # A supported reference packet from one induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}

/-- Balance for some determinant twist on the target spectrum. -/
def TwistBalance (B : PacketTable.{u,v,w,i,g,max g r,o} K) (x : Key K) : Prop :=
  ∃ (t : B.S.DetTwist (B.P x).group) (hz : (B.P x).family.det (z _) = 0), BalancedMarks t hz

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

theorem SignedPairs.balance_of_injective (pairs : R.SignedPairs p) (reg : (B.group x).haar.Regular)
    (hi : Function.Injective (PacketDetermination.mark (B.packet x))) : B.TwistBalance x := by
  obtain ⟨χ,hz,hχ,_⟩ := pairs
  obtain ⟨d,_⟩ := (Tempered.residualSpectrum B x reg).2.2 χ hχ
  exact ⟨d,hz,balancedMarks_of_injective d hz hi⟩

namespace Models
variable {M : R.ActionAt p}

theorem word_value (h : R.Models p M) (s : A (B.P x).I) (w : p.Word)
    (hw : (B.P x).family.centralRelations.mkQ (p.component w) =
      (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))
    (f : B.S.Test (B.P x).group) : M.value s f = R.value p w f := by
  unfold ComponentAction.value value
  refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
  intro j _
  dsimp only
  rw [← hw, h j w]

/-- The induced packet can be compared on supported tests before the
opposite-component identity for the target is known. -/
theorem reference (h : R.Models p M) (d : M.Marking) (T : R.WordComparisons x F)
    (whole : R.WholeModel x) (desc : R.Descent p) (pairs : R.SignedPairs p) :
    B.SupportedReference x d.packet := by
  obtain ⟨χ,hz,hχ,cov⟩ := pairs
  have lift (s : A (B.P x).I) : ∃ w : p.Word,
      (B.P x).family.centralRelations.mkQ (p.component w) =
        (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur) ∧
      (B.P x).family.det (p.component w) = (B.P x).family.det s := by
    obtain ⟨w,hw⟩ := p.word_lifts ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))
    refine ⟨w,hw,?_⟩
    have e : (B.P x).family.det (p.component w) = (B.P x).family.det (s + (B.P x).sArthur) :=
      congrArg ((B.P x).family.evenDet hz) hw
    rwa [map_add, ECR.Parameter.det_sArthur, add_zero] at e
  constructor
  · intro s f hf
    obtain ⟨w,hw,he⟩ := lift s
    have hs : B.S.Support (B.P x) (p.component w + (B.P x).sArthur) f := by
      apply B.S.support_of_component
      rwa [map_add, ECR.Parameter.det_sArthur, add_zero, he]
    refine Eq.symm ((d.distribution s f).trans ?_)
    refine (word_value.{u,v,w,i,g,r,o,a} (R := R) (p := p) h s w hw f).trans ?_
    refine (T.supported p w f hs).trans ((T.whole_value _ f hs).trans
      ((whole.value _ f).trans ?_))
    have ha : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
    simp only [ECR.Spectrum.distribution, add_assoc, ha, add_zero, hw]
  intro s f hf
  obtain ⟨w,hw,he⟩ := lift s
  refine (d.distribution s f).trans ?_
  refine (word_value.{u,v,w,i,g,r,o,a} (R := R) (p := p) h s w hw f).trans ?_
  exact ReflectionPairs.vanish.{u,v,w,i,g,max g r,o,a} (R := R) (p := p)
    cov desc hχ w f (by rwa [he])

end Models

namespace WordComparisons
variable (T : R.WordComparisons x F) (m : R.WholeModel x)
include T m

theorem parity_support (desc : R.Descent p) (lists : R.Lists p) (pairs : R.SignedPairs p)
    (balance : B.TwistBalance x) : B.DetSupport x := by
  obtain ⟨M,hm⟩ := desc.models lists
  obtain ⟨d⟩ := M.marking
  obtain ⟨t,hz,bt⟩ := balance
  have ref := Models.reference.{u,v,w,i,g,r,o,a} (R := R) (p := p) hm d T m desc pairs
  exact SupportedReference.detSupport (B := B) (x := x) t hz ref (B.splitComponentTests x) bt

open private whole_shift from Langlands.Endoscopy.Classification.CharacterLevels

theorem parity_generators (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (he : B.C.kind (B.P x).group = .evenO) (ht : 0 < p.t) (law : R.ActionLaws p)
    (hu : ∀ c : p.Class, IsUnitarizable (R.ind p c)) (pairs : R.SignedPairs p)
    (balance : B.TwistBalance x) : R.GeneratorTests (whole B x) := by
  have hp : 0 < x.G.degree := lt_of_le_of_lt (Nat.zero_le _) (p.proper ht).smaller
  obtain ⟨⟨lists⟩,_⟩ := lists_of_unitary.{u,v,w,i,g,r,o,a} (R := R) (p := p) T hd m law hp hu
  have desc := law.descent (T.kernelTraces (central_det_evenO hd) p)
  have hs := parity_support.{u,v,w,i,g,r,o,a} (R := R) (p := p) T m desc lists pairs balance he
  intro w _ f hf
  have h := hs ((whole B x).component w + (B.P x).sArthur) f
    (by rwa [map_add, ECR.Parameter.det_sArthur, add_zero])
  rwa [← m.value, whole_shift] at h

end WordComparisons
end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
