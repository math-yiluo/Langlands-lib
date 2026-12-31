import Langlands.Endoscopy.CoTempered.MixedSourceConjugation
import Langlands.Endoscopy.Classification.AubertCharts
import Langlands.Endoscopy.Classification.LocalOrthogonalAubert

/-! # Ordinary terms from an index-two Aubert model -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts TwistedAubert
open MixedSourceLevis
open scoped Classical
universe u v w i g r o a

/-- Use the same parabolics in the index-two complex and the ordered comparison.
The equivalence records removed roots and intertwines the two actions on labels. -/
def MixedSourceExtensionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {x : Key K} (A : B.Models) (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (E : LocalGroup.ExtensionChart.{g,r} (B.group x)) (j : ↥(standard x.G) ≃ Finset E.Roots),
    letI := E.finite
    letI := E.order
    letI := E.nonarch
    A (B.P x).group = E.models →
    (∀ q : ↥(standard x.G), splitRank x.G q.val = E.data.z + (j q).card) →
    (∀ q : ↥(standard x.G),
      j ⟨mate x.G q.val, mate_mem x.G q.property⟩ = (j q).map E.data.F.a.toEmbedding) →
    (∀ q : ↥(standard x.G),
      let P := Z.ordinaryChart e q.val
      P.P = E.data.P (j q) ∧ P.M = E.data.M (j q) ∧ P.U = E.data.U (j q)) →
    A.Induction x 0 Z.ambient ∧ ∀ q ∈ standard x.G,
      ConjugateCuts (Z.ordinaryChart e q) (Z.ordinaryChart e (mate x.G q))

#check MixedSourceExtensionStatement
end Langlands.Endoscopy.CoTempered
