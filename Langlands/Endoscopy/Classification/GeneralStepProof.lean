import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.Classification.ComponentInductionProof
import Langlands.Endoscopy.Classification.LocalAubertProof
import Langlands.Endoscopy.Classification.StagedInduction
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof
import Langlands.Endoscopy.Classification.ResidualDeterminant

/-! # The mixed parameter step from isolated and induced distributions -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet ECR.Parabolic
open scoped Classical

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {x : Key K}

open private split_value from
  Langlands.Endoscopy.Classification.ResidualDeterminant
open private component_character from
  Langlands.Endoscopy.Classification.ResidualDeterminant
open private detPacket from
  Langlands.Endoscopy.Classification.ResidualDeterminant
open private det_value from
  Langlands.Endoscopy.Classification.ResidualDeterminant

namespace Transfers.Operators.MixedTests
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ} (T : R.MixedTests x F)
include T

theorem action (hv : ∀ s f, B.S.distribution (B.P x) (B.packet x) s f = F s f) :
    B.EvenAction x := by
  intro he
  obtain ⟨hp, hreg, hz, hzero, _⟩ := T.even he
  have hi : (B.group x).identity.toSubgroup.index = 2 := by
    rw [← B.group_eq x] at hp
    exact (B.components _ hp).trans (congrArg ECR.Kind.index he)
  obtain ⟨χ,hχ⟩ := component_character hi
  obtain ⟨_,ht,hd⟩ := Tempered.residualSpectrum B x hreg
  obtain ⟨d,hm⟩ := hd χ hχ
  refine ⟨χ,d,hχ,hm,?_⟩
  have hagree : ∀ s f, B.S.distribution (B.P x) (detPacket d hz) s f =
      B.S.distribution (B.P x) (B.packet x) s f := by
    intro s f
    obtain ⟨f₁,f₂,h₁,h₂,h⟩ := ht.split ((B.P x).family.det s) f
    rw [split_value _ s f f₁ f₂ h, split_value (B.packet x) s f f₁ f₂ h,
      det_value d hz s h₁, det_value d hz s h₂, CharTwo.add_self_eq_zero,
      AddChar.map_zero_eq_one, one_mul, hv s f₂, hzero s f₂ h₂, mul_zero]
  obtain ⟨e,hl,hc⟩ := (packetDetermination B x (detPacket d hz) (B.packet x)).1.mp hagree
  exact ⟨⟨e,hl,fun j s => hc j ((B.P x).family.centralRelations.mkQ s)⟩⟩

theorem ordered_single (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) s f) (h : (D.E x s).Tests) (hh : (D.E x s).Matches f h) :
    (D.E x s).value h = F s f := by
  have hm : MatchesSum (D.E x s) f (fun _ : Fin 1 => h) := by
    simpa [MatchesSum, ECR.Endoscopic.Matches] using hh
  simpa using T.ordered s f hf 1 _ hm

private theorem supported (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) (p.component z + (B.P x).sArthur) f) :
    F (p.component z + (B.P x).sArthur) f = R.value p z f := by
  obtain ⟨n,h,hh,hv⟩ := T.intertwining p z f hf
  exact (T.ordered _ f hf n h hh).symm.trans hv

set_option maxHeartbeats 800000 in
/-- The signed trace is itself a packet distribution at the word, before
comparing with the specified table. -/
private theorem word_packet (p : B.Presentation x) (z : p.Word) :
    ∃ Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x),
      ∀ f, B.S.distribution (B.P x) Q (p.component z + (B.P x).sArthur) f = R.value p z f := by
  obtain ⟨hd, ⟨l⟩⟩ := T.descent p
  obtain ⟨M,hm⟩ := hd.models l
  obtain ⟨d⟩ := M.marking
  refine ⟨d.packet, fun f => ?_⟩
  have hs : (B.P x).sArthur + (B.P x).sArthur = 0 :=
    funext fun _ => CharTwo.add_self_eq_zero _
  rw [d.distribution]
  unfold ComponentAction.value value
  refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
  intro j _
  dsimp only
  rw [add_assoc, hs, add_zero, hm j z]

theorem all_tests (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (hv : ∀ s f, B.S.distribution (B.P x) Q s f = F s f)
    (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) Q (p.component z + (B.P x).sArthur) f = R.value p z f := by
  by_cases he : B.C.kind (B.P x).group = .evenO
  · obtain ⟨_,hreg,_,hz,hr⟩ := T.even he
    obtain ⟨_,ht,_⟩ := Tempered.residualSpectrum B x hreg
    obtain ⟨f₁,f₂,h₁,h₂,h⟩ := ht.split ((B.P x).family.det (p.component z)) f
    have hs := (B.S.support_shift (B.P x) (p.component z) f₁).mpr
      (B.S.support_of_component h₁)
    obtain ⟨P,hP⟩ := T.word_packet p z
    rw [split_value Q _ f f₁ f₂ h, ← hP f, split_value P _ f f₁ f₂ h, hP, hP, hv, hv,
      T.supported p z _ hs, hr p z f₂ h₂, hz _ f₂]
    simpa only [map_add, ECR.Parameter.det_sArthur, add_zero] using h₂
  · exact (hv _ f).trans (T.supported p z f (fun e => (he e).elim))

theorem determines (hv : ∀ s f, B.S.distribution (B.P x) (B.packet x) s f = F s f)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (F' : A (B.P x).I → B.S.Test (B.P x).group → ℂ)
    (T' : R.MixedTests x F') (hQ : ∀ s f, B.S.distribution (B.P x) Q s f = F' s f) :
    Q.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _) := by
  apply (packetDetermination B x Q (B.packet x)).1.mp
  intro s f
  let p := Presentation.whole B x
  obtain ⟨z,hz⟩ := p.word_lifts ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))
  have hs : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  have h := (T'.all_tests Q hQ p z f).trans (T.all_tests (B.packet x) hv p z f).symm
  simpa only [ECR.Spectrum.distribution, add_assoc, hs, add_zero, hz] using h

theorem relations (hv : ∀ s f, B.S.distribution (B.P x) (B.packet x) s f = F s f) :
    D.ECR1 x ∧ D.ECR2 x ∧ R.ALIR x := by
  have h₂ : D.ECR2 x := fun s f hf h hh => (T.ordered_single s f hf h hh).trans (hv s f).symm
  refine ⟨fun f h hh => (T.principal f h hh).trans (hv 0 h.val).symm, h₂, ?_⟩
  exact ((((inductionByComponents.{u,v,w,i,g,r,o,0,a}.2 (B := B) (x := x)).2 R).2 h₂
    T.descent).mpr (T.all_tests (B.packet x) hv))

end Transfers.Operators.MixedTests

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}

private theorem IsolatedRow.value_eq (h : R.IsolatedRow x) :
    ∃ F, R.MixedTests x F ∧ ∀ s f, B.S.distribution (B.P x) (B.packet x) s f = F s f := by
  obtain ⟨Z,E,ha,ht⟩ := h
  exact ⟨Z.normalized, ht, fun s f =>
    (distribution_of_matches (B := B) ha s f).trans (E.distribution s f)⟩

private theorem InducedRow.value_eq {p : B.ProperInduction x} (h : R.InducedRow p) :
    R.NormalizedInduction x ∧ ∃ F, R.MixedTests x F ∧
      ∀ s f, B.S.distribution (B.P x) (B.packet x) s f = F s f := by
  obtain ⟨P,M,hP,ht,ha⟩ := h
  obtain ⟨d⟩ := M.marking
  have hv : ∀ s f, B.S.distribution (B.P x) (B.packet x) s f = M.value s f :=
    fun s f => (distribution_of_matches (B := B) (ha d) s f).trans (d.distribution s f)
  obtain ⟨d',_,hd'⟩ :=
    (inductionByComponents.{u,v,w,i,g,r,o,0,a}.2 (B := B) (x := x)).1 p R.linear P M
  exact ⟨⟨p,P,hP,d',hd'.mpr fun s f => (hv s f).symm⟩,M.value,ht,hv⟩

end Transfers.Operators
end PacketTable

namespace LocalSystem
variable {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {C : Comparisons W} {G : Index (Quadratic W)}

theorem MixedRow.relations {ψ : G.Param} (h : L.MixedRow G ψ)
    (hs : (L.claims C).SmallerPackets G) (hn : ¬ G.Tempered ψ) :
    L.Relations G ψ ∧ (L.table G.extension).EvenAction (G.key ψ) ∧
      (¬ (L.table G.extension).DistinctGood (G.key ψ) →
        (L.ops G.extension).NormalizedInduction (G.key ψ)) := by
  let B := L.table G.extension
  let R := L.ops G.extension
  let x := G.key ψ
  have hc : (¬ B.DistinctGood x → R.NormalizedInduction x) ∧
      ∃ F, R.MixedTests x F ∧ ∀ s f, B.S.distribution (B.P x) (B.packet x) s f = F s f := by
    by_cases hd : B.DistinctGood x
    · exact ⟨fun he => (he hd).elim, (h.1 hd).value_eq⟩
    obtain ⟨hr,hi⟩ := h.2 hd
    obtain ⟨p,hp⟩ := hr.proper (L.presents _ x) hn hd
    obtain ⟨hN,hF⟩ := (hi p hp (hs _ p.smaller p.residual.ψ)).value_eq
    exact ⟨fun _ => hN,hF⟩
  obtain ⟨hN,F,T,hv⟩ := hc
  obtain ⟨h₁,h₂,h₃⟩ := T.relations hv
  have hu : B.Paired x :=
    ⟨L.presents _ x, fun j s =>
      PacketTable.character_sign (B := B) (P := B.P x) ((B.packet x).pairing j) s⟩
  exact ⟨⟨⟨hu,h₁,h₂⟩,h₃⟩,T.action hv,hN⟩

theorem MixedInput.allParameters (h : L.MixedInput C G) (hs : (L.claims C).SmallerPackets G)
    (hr : C.restricted G) (ht : ∀ ψ, G.Tempered ψ → L.Relations G ψ)
    (hc : (L.claims C).CoRelations G) : (L.claims C).AllParameters G := by
  intro ψ
  by_cases h₁ : G.Tempered ψ
  · exact ht ψ h₁
  by_cases h₂ : G.CoTempered ψ
  · exact hc ψ h₂
  exact ((h hs hr ht hc ψ h₁ h₂).relations hs h₁).1

theorem MixedInput.generalFor (h : L.MixedInput C G)
    (T : ∀ H : Index (Quadratic W), H.Param → Prop) :
    let A := { L.claims C with temperedMembers := T }
    A.Below G → C.restricted G → A.TemperedStage G → A.CoStage G → A.CoRelations G →
      ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → A.Relations G ψ := by
  intro A hb hr ht _ hc ψ hn hnc
  have hs : (L.claims C).SmallerPackets G := by
    intro H hH
    obtain ⟨_,_,_,_,_,_,_,ha,_⟩ := hb H hH
    exact ha
  exact ((h hs hr (fun φ hφ => (ht φ hφ).1) hc ψ hn hnc).relations hs hn).1

theorem MixedInput.general (h : L.MixedInput C G) : L.General C G :=
  h.generalFor (L.claims C).temperedMembers

end LocalSystem

theorem generalStep : GeneralStepStatement.{u,v,w,i,g,r,o,a} := by
  constructor
  · intro W _ _ K B D R x F T hv
    obtain ⟨h₁,h₂,h₃⟩ := T.relations hv
    exact ⟨h₁,h₂,h₃,T.action hv,T.determines hv⟩
  intro W _ _ L C A
  refine ⟨fun G h => h.general, ?_, ?_, ?_⟩
  · intro G h hs hr ht hc
    exact ⟨h.allParameters hs hr ht hc, fun ψ hn hnc =>
      ((h hs hr ht hc ψ hn hnc).relations hs hn).2⟩
  · intro h hs hr ht hc
    have hn := Index.mixedPlane_not_tempered W
    have hnc := Index.mixedPlane_not_coTempered W
    exact ((h hs hr (fun φ hφ => (ht φ hφ).1) hc _ hn hnc).relations hs hn).1
  · intro T A' h s
    have steps : A'.Steps :=
      ⟨s.restricted, s.tempered, s.co, s.prepare, s.bridge, fun G => (h G).generalFor T,
        s.late, s.unitarity, s.finalComparison⟩
    exact ⟨steps, stagedInduction W (standardDescent _) A' steps⟩

end Langlands.Endoscopy.Classification
