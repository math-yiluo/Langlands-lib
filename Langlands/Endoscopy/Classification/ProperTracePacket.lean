import Langlands.Endoscopy.Classification.WordParity

/-! # Constructing the packet from proper word traces -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section Values
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}
    {P Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- Values on the allowed tests, with zero on the complementary component
in the full even orthogonal case. -/
structure PacketValues (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)) : Prop where
  supported : ∀ s f, B.S.Support (B.P x) s f → B.S.distribution (B.P x) Q s f = F s f
  off : B.C.kind (B.P x).group = .evenO → ∀ s f, B.S.OnComponent ((B.P x).family.det s + 1) f →
    B.S.distribution (B.P x) Q s f = 0

namespace PacketValues
open private split_value from Langlands.Endoscopy.Classification.ResidualDeterminant

theorem unique (h : B.PacketValues x F P) (k : B.PacketValues x F Q) :
    P.Matches Q (Equiv.refl _) (AddEquiv.refl _) := by
  apply (packetDetermination B x P Q).1.mp
  intro s f
  by_cases he : B.C.kind (B.P x).group = .evenO
  · obtain ⟨f₁,f₂,h₁,h₂,hs⟩ := (B.splitComponentTests x).split ((B.P x).family.det s) f
    have hf := B.S.support_of_component (P := B.P x) (s := s) h₁
    rw [split_value P s f f₁ f₂ hs, split_value Q s f f₁ f₂ hs, h.supported s f₁ hf,
      k.supported s f₁ hf, h.off he s f₂ h₂, k.off he s f₂ h₂]
  have hf : B.S.Support (B.P x) s f := fun e => (he e).elim
  exact (h.supported s f hf).trans (k.supported s f hf).symm

theorem ecr1 (h : B.PacketValues x F Q)
    (principal : ∀ f g, (D.L x).matching (D.L x).principal f g →
      (D.L x).extendedTheta f = F 0 g.val) : ECR.ECR1Statement Q (D.L x) := by
  intro f g m
  exact (principal f g m).trans (h.supported 0 g.val (fun _ =>
    ⟨fun _ => g.property, fun hn => (hn ((B.P x).family.plus.zero_mem)).elim⟩)).symm

theorem ecr2 (h : B.PacketValues x F Q)
    (ordered : ∀ s f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t →
      (D.E x s).value t = F s f) (s : A (B.P x).I) : ECR.ECR2Statement Q (D.E x s) := by
  intro f hf t ht
  exact (ordered s f hf t ht).trans (h.supported s f hf).symm

end PacketValues
end Values

namespace Transfers.Operators
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}

/-- One positive presentation. A supported value may be computed with any
one word above the shifted class. The word can depend on the test. -/
structure LiftedTraces (R : D.Operators) (p : B.Presentation x)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop where
  positive : 0 < p.t
  descent : R.Descent p
  lists : Nonempty (R.Lists p)
  pairs : B.C.kind (B.P x).group = .evenO → R.SignedPairs p
  lift : ∀ s f, B.S.Support (B.P x) s f → ∃ w : p.Word,
    (B.P x).family.centralRelations.mkQ (p.component w) =
      (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur) ∧ R.value p w f = F s f

namespace LiftedTraces
variable (T : R.LiftedTraces.{u,v,w,i,g,r,o,a} p F)
include T

theorem values {M : R.ActionAt p} (hm : R.Models p M) (d : M.Marking) :
    B.PacketValues x F d.packet := by
  constructor
  · intro s f hf
    obtain ⟨w,hw,hv⟩ := T.lift s f hf
    exact (d.distribution s f).trans ((Models.word_value.{u,v,w,i,g,r,o,a} (R := R) (p := p)
      hm s w hw f).trans hv)
  intro he s f hf
  obtain ⟨χ,hz,hχ,cov⟩ := T.pairs he
  obtain ⟨w,hw⟩ := p.word_lifts ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))
  have e : (B.P x).family.det (p.component w) = (B.P x).family.det (s + (B.P x).sArthur) :=
    congrArg ((B.P x).family.evenDet hz) hw
  rw [map_add, ECR.Parameter.det_sArthur, add_zero] at e
  refine (d.distribution s f).trans ?_
  refine (Models.word_value.{u,v,w,i,g,r,o,a} (R := R) (p := p) hm s w hw f).trans ?_
  exact cov.vanish T.descent hχ w f (by rwa [e])

theorem exists_packet : ∃ Q, B.PacketValues x F Q := by
  obtain ⟨l⟩ := T.lists
  obtain ⟨M,hm⟩ := T.descent.models l
  obtain ⟨d⟩ := M.marking
  exact ⟨d.packet, values.{u,v,w,i,g,r,o,a} T hm d⟩

/-- The same packet counts the summands in every such presentation, with
their residual pairings and the eigencharacters of the component action. -/
theorem identify (h : B.PacketValues x F Q) :
    ∃ (M : R.ActionAt p) (d : M.Marking), R.Models p M ∧ d.Restricts ∧
      d.packet.Matches Q (Equiv.refl _) (AddEquiv.refl _) := by
  obtain ⟨l⟩ := T.lists
  obtain ⟨M,hm⟩ := T.descent.models l
  obtain ⟨d⟩ := M.marking
  exact ⟨M,d,hm,d.restricts,(values.{u,v,w,i,g,r,o,a} T hm d).unique h⟩

theorem all_words (h : B.PacketValues x F Q) (w : p.Word) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) Q (p.component w + (B.P x).sArthur) f = R.value p w f := by
  obtain ⟨M,d,hm,_,he⟩ := identify.{u,v,w,i,g,r,o,a} T h
  refine (distribution_of_matches (B := B) (P := B.P x) he _ f).trans ((d.distribution _ f).trans ?_)
  refine Models.word_value.{u,v,w,i,g,r,o,a} (R := R) (p := p) hm _ w ?_ f
  have ha : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  rw [add_assoc, ha, add_zero]

end LiftedTraces
end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
