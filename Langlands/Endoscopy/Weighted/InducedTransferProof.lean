import Langlands.Endoscopy.Weighted.InducedTransfer
import Langlands.Endoscopy.Weighted.PairedTransferProof

/-! # The transferred identity at the two projected vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection

universe u v w t r s
universe vA wA iA jA kA sA tA vB wB iB jB kB sB tB
universe vC wC iC jC kC sC tC vD wD iD jD kD sD tD

theorem inducedTransfer :
    InducedTransferStatement.{u,v,w,t,r,s,vA,wA,iA,jA,kA,sA,tA,vB,wB,iB,jB,kB,sB,tB,
      vC,wC,iC,jC,kC,sC,tC,vD,wD,iD,jD,kD,sD,tD} := by
  intro D K B Γ _ _ E Λ _ _ _ _ X _ _ _ _ C hL F _ _ _ _ _ π I
    k _ _ π₀ L _ _ _ _ π' P Q U V hlt ho hs hu
  have hreg (x : X.Common) : (V x).j = (I x).j ∧
      PairedRegularIdentity (I x).M π (I x).j (V x).S (V x).T := by
    have hx : pairedPrimeBound (I x).ψ < ringChar k :=
      lt_of_le_of_lt (Finset.le_sup (f := fun y => pairedPrimeBound (I y).ψ)
        (Finset.mem_univ x)) hlt
    obtain ⟨_, _, _, _, h⟩ :=
      (pairedMatching (I x).M k π' F P.frame.card Q.frame.card hx).2 P Q
    have hj := (h (U x).units (V x).units).2.1.unique (V x).maps (I x).transport
    refine ⟨hj, ?_⟩
    rw [← hj]
    exact ((pairedTransfer (I x).M P Q (U x) (V x) hx).2.2 (ho x)).2.2.1 (hs x) (hu x)
  refine ⟨hreg, ?_⟩
  intro hd sI sJ hI hJ
  let S : ∀ x, (I x).Values := fun x => ⟨(V x).S, (V x).T⟩
  exact hd X C hL π I S sI sJ hI hJ (fun x => (hreg x).2)

end Langlands.Endoscopy.Weighted
