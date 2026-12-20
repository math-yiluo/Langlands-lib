import Langlands.Endoscopy.Generic.TableComparison
import Langlands.Endoscopy.Generic.TableCoordinatesProof
import Langlands.Endoscopy.Generic.GermSymmetryProof
import Langlands.Endoscopy.Generic.GermTestProof
import Langlands.Endoscopy.Generic.ClassicalComparisonProof

/-! # From three table charts to compatible tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis Tempered Packet ECR
open ClassicalPacket
universe u v w i g r o j b h z e a m p k l n q

private theorem tableChart_coordinates
    (coord : TableCoordinatesStatement.{u,v,w,i,g,r,o,j,b,h,z,e})
    {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
    {X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P}
    {w' : WhittakerDatum F X.G} (H : TableChart B X w') : ∃ U, H.Realizes U := by
  obtain ⟨x, rfl⟩ := H.key
  obtain ⟨U, hb, ht, hc⟩ := (coord B x X w' H.onto).2 H.β H.measure H.c H.involutive H.fibre
  exact ⟨U, hb, hc, by rw [ht]; intro; rfl⟩

/-- The connected comparison from coordinates, the outer symmetry of
germs, the realization of the regular test and the classical comparison. -/
theorem tableComparison_of_inputs
    (coord : TableCoordinatesStatement.{u,v,w,i,g,r,o,j,b,h,z,e})
    (symm : GermSymmetryStatement.{h,j,z,m,k})
    (symm' : GermSymmetryStatement.{h,j,z,p,l})
    (test : GermTestStatement.{h,h,j,j,z,z,m,p,k,l,n,q})
    (compare : ClassicalComparisonStatement.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,l}) :
    TableComparisonStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q} := by
  intro F _ _ _ _ _ W _ _ K B P X w' s D hD
  obtain ⟨H, J, L, h⟩ := hD
  obtain ⟨U, hU⟩ := tableChart_coordinates coord H
  obtain ⟨V, hV⟩ := tableChart_coordinates coord J
  obtain ⟨N, hN⟩ := tableChart_coordinates coord L
  obtain ⟨A⟩ := h U V N hU hV hN
  let := A.finiteO
  let := A.finite
  let := H.right
  let := J.right
  let := L.right
  obtain ⟨C, C', hC⟩ := test A.ψ X.μ (D.pos.μ.prod D.neg.μ) X.Q.characters
    (D.tensor.characters D.pos D.neg) (averagedMatching D U V N) w'.U w'.χ _ _ A.germs
  obtain ⟨τ, hτ⟩ := symm _ _ A.source
  obtain ⟨σ, hσ⟩ := symm' _ _ A.positive
  obtain ⟨ρ, hρ⟩ := symm' _ _ A.negative
  exact (compare X).2 w' D U V N A.plus A.minus (A.germs.test C C' hC)
    (RingEquiv.refl F) continuous_id continuous_id τ σ ρ
    (hτ _ _ hC.scaled) (hσ _ _ hC.scaled') (hρ _ _ hC.scaled')

/-- The table charts realize the connected comparison at the split. -/
theorem tableComparison :
    TableComparisonStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q} :=
  tableComparison_of_inputs tableCoordinates germSymmetry germSymmetry germTest
    classicalComparison

end Langlands.Endoscopy.Generic
