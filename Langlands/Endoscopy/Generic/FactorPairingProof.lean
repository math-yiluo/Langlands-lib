import Langlands.Endoscopy.Generic.FactorPairing
import Langlands.Endoscopy.Generic.PrincipalCalibrationProof
import Langlands.Endoscopy.Generic.FactorStepProof

/-! # The singleton case and the factor calculation at a tempered key -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Whittaker Tempered Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p k y l q t d f c n s τ α β γ

set_option maxHeartbeats 750000 in
set_option maxRecDepth 4000 in
/-- Obtain the side multiplicities directly from their principal tests. -/
theorem factorPairing :
    FactorPairingStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q,t,d,f,c,n,s,τ,α,β,γ} := by
  intro p₀ _ F W _ _ K B D M X x w' ht hecr hsrc step
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let Z := X.packet x
  have src := principalCalibration B D x.val Z w' (X.presents x) ht hecr hsrc
  refine ⟨src, ?_⟩
  rcases (Nat.succ_le_of_lt (Fintype.card_pos (α := Z.Q.I))).eq_or_lt with card | card
  · obtain ⟨i, hi, hu⟩ := src.2
    refine ⟨i, hi, hu, ?_⟩
    intro v
    obtain ⟨x₀, rfl⟩ := (Z.equiv w').surjective v
    obtain ⟨j, hj⟩ := Z.onto w' 0
    obtain ⟨k, hall⟩ := Fintype.card_eq_one_iff.mp card.symm
    rw [(hall j).trans (hall i).symm] at hj
    exact (Z.trace w' i x₀.toAdd).trans (congrArg
      (fun χ : AddChar (Z.labels w').B ℂ => χ x₀.toAdd) hj)
  · apply factorStep.{u,v,w,i,g,r,o,j,b,h,z,e,a,t,d,f,c,n,s,τ,α,β,γ} F B M X x w' ht card src.1
    intro s₀ hs hn
    obtain ⟨hp, hm, e₁, e₂, c₁, c₂, rel, data⟩ := step card s₀ hs hn
    let C := D.choice x.val s₀
    refine ⟨_, C, hp, hm, ?_, ?_, rel, data⟩
    · exact fun ht₁ wp => principalCalibration B D C.pos.key (X.packet ⟨_, hp⟩) wp
        (X.presents ⟨_, hp⟩) ht₁ e₁ (c₁ wp)
    · exact fun ht₂ wn => principalCalibration B D C.neg.key (X.packet ⟨_, hm⟩) wn
        (X.presents ⟨_, hm⟩) ht₂ e₂ (c₂ wn)

end Langlands.Endoscopy.Generic
