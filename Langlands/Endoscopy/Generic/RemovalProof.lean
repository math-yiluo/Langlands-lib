import Langlands.Endoscopy.Generic.Removal
import Langlands.Endoscopy.Tempered.ConnectedRemovalProof

/-! # Specialization of the connected scalar removal to Whittaker data and packets -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered
universe g m h j i a v x z o p k l s t d e

/-- The connected scalar removal, applied to the characters and pairing of
the Levi packet `Qₘ`, to the unipotent subgroups and characters of the
Whittaker data, and to the endoscopic packet `D` with its labels, stable
weights, fixed degrees and lower strong genericity at each regular datum. -/
theorem removalOfConnected
    (connected : ConnectedRemovalStatement.{g,m,h,j,i,a,v,x,z,o,p,k,l,s,t}) :
    RemovalStatement.{g,m,h,j,i,a,v,x,z,o,p,k,l,s,t,d,e} := by
  intro F _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ M _ _ P q δ w wₘ φ φₘ Sₘ _ _ Cₘ Qₘ u W D
    levi lower closedP closedU compact limit openχ geometry smooth one fixed R hR T A
    fixes B _ w' test
  exact connected μ P q δ w.U w.χ wₘ.U wₘ.χ Qₘ.characters Qₘ.pairing.value W
    closedP closedU compact limit openχ geometry smooth one levi fixed hR T A fixes
    D.ν D.packet.characters D.matching (fun r => (w' r).U) (fun r => (w' r).χ) test
    (fun r => (D.labels (w' r)).value) D.stable (fun r => D.degree (w' r))
    (fun r => lower (w' r))

/-- Scalar removal for the Levi packet and the endoscopic packet of D.2.1:
the specialization of `Tempered.connectedRemoval`. -/
theorem removal : RemovalStatement.{g,m,h,j,i,a,v,x,z,o,p,k,l,s,t,d,e} :=
  removalOfConnected connectedRemoval

end Langlands.Endoscopy.Generic
