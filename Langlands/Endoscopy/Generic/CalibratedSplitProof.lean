import Langlands.Endoscopy.Generic.CalibratedSplit
import Langlands.Endoscopy.Generic.CalibratedGermsProof
import Langlands.Endoscopy.Generic.CoupledRowsProof
import Langlands.Endoscopy.Generic.ProductMultiplicityProof

/-! # Assembly of the regular comparison on an ordered split -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p k l n q s

set_option maxHeartbeats 550000 in
set_option maxRecDepth 4000 in
/-- Calibrate the rows before applying either of the two outer averages. -/
theorem calibratedSplit : CalibratedSplitStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q,s} := by
  intro p₀ _ F C S P X w' s₀ D U V N data src pos neg
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let M := fun f g => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N g)
  cases data with
  | mk gr gr' ψ dF O _ R _ plus minus A B _ _ _ _ a₀ d d' f f' I Y Z
    rank q₀ c L L' V₁ V₂ _ _ _ _ _ _ _ _ _ _ β₁ β₂ C₀ C₁ C₂ ι
    W W₁ W₂ _ _ _ _ _ _ _ _ _ τ τ₁ τ₂ Q Q' Δ Λ t δ weights E E₁ E₂
    htr hι hτ hτ₁ hτ₂ hε hw hs hΛ hA hB hU hU' hv hi hd hd' hM hc
    hnorm hshift hz he he₁ he₂ h₁ h₂ =>
    have ltgt (r : R) : GermModel.Lattices.{h,j,z,p,l,q} B r ((plus r).U.prod (minus r).U)
        (prodCharacter (plus r).χ (minus r).χ) :=
      ⟨hU' r, (productMultiplicity _ _ _ _ D.pos.Q.π D.neg.Q.π (pos (plus r)) (neg (minus r))).1⟩
    have hsrc : GermModel.Lattices.{h,j,z,m,k,n} A a₀ w'.U w'.χ := ⟨hU, src.1⟩
    obtain ⟨inv, inv', J, eA, eB, -, -, -, hJ, -⟩ :=
      calibratedGerms F.canonicalTopologicalData ψ dF X.μ (D.pos.μ.prod D.neg.μ)
        X.Q.characters (D.tensor.characters D.pos D.neg) A B w'.U w'.χ _ _ a₀ f f' Y Z M
        rank q₀ c L L' β₁ β₂ C₀ C₁ C₂ htr ι hι τ τ₁ τ₂ hτ hτ₁ hτ₂ Δ hε Λ t δ weights
        hw hs hΛ hA hB hsrc ltgt hv hi hd hd' hM hc hnorm hshift hz
    exact coupledRows X w' D U V N ψ O R plus minus J A B Y Z E E₁ E₂ eA eB hJ inv inv'
      he he₁ he₂ h₁ h₂


end Langlands.Endoscopy.Generic
