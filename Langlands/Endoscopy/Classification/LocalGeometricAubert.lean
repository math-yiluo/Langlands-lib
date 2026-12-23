import Langlands.Endoscopy.Classification.LocalOrthogonalSign
import Langlands.Endoscopy.Classification.SwapEndoscopy
import Langlands.Endoscopy.Classification.LocalPrincipalReduction
import Langlands.Endoscopy.Classification.LocalAubertInput
import Langlands.Endoscopy.Classification.LocalAubertRangeProof
import Langlands.Endoscopy.CoTempered.StarCatalogProof
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.LocalField.PadicBridge

/-! # Both co-tempered transfers from the same geometric operators -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Packet PacketTable PacketTable.AubertFamily CoTempered
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d

variable {W : Type u} [Group W] [TopologicalSpace W]

/-- Data at a single co-tempered parameter. The sign computation and the
ordered transfer use the same models, including their disconnected terms.
Both systems of cuts refer to the row normalization of the point system. -/
structure GeometricData (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    {G : Index (Quadratic W)} (ψ : G.Param) (c : G.CoTempered ψ) (P : StarPlace.{t,u} W) where
  ops : (L.table G.extension).GeometricOperators.{u,v,w,i,g,r,o,t} P.F.Carrier
  U : (L.table G.extension).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree
  bases : U.Bases
  M : StarFieldModels P (L.table G.extension)
  coord : PacketCoordinates (L.table G.extension)
  signs : ops.SignInput.{u,v,w,i,g,r,o,t,l,t,b,m} bases M
  endoscopy : OrderedData (L.row.transfer G.extension) M ops.operators.models
    (U.source (G.key ψ) le_rfl c).swap
  Y : GLComparison.{u,v,w,i,g,max g (t+1) r,o,a,t,d} (L.row.transfer G.extension)
    (U.source (G.key ψ) le_rfl c).swap (P.E.asPadicField (p := P.p)).canonicalTopologicalData
  principal : Y.PrincipalData
  norm : principal.Normalized U.J
  jac : principal.Jacquet
  ind : principal.Induction
  haar : Y.transport.SameHaar
  matching : Y.SameMatching
  detects : Y.Detects (U.R.beta ((L.table G.extension).P (G.key ψ)).blocks)

namespace GeometricData
variable {L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W}
    {G : Index (Quadratic W)} {ψ : G.Param} {c : G.CoTempered ψ} {P : StarPlace.{t,u} W}
    (H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P)

/-- Simultaneous output in the two normalizations. The point formulas
include both intermediate virtual transfers, with ordered factors. -/
def Conclusion : Prop :=
  let D := L.transfer G.extension
  let x := G.key ψ
  (H.U.source x le_rfl c).Prescribed H.U.J ∧
  L.row.Character G ψ ∧ L.PointCharacter G ψ ∧
  ((L.table G.extension).packet x).MultiplicityFree ∧
  H.U.PointPrincipal D x le_rfl c H.Y.cuts ∧
  ∃ cl : Closed (n := G.degree) D x, H.U.PointEndoscopic D x le_rfl c cl

variable (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})
    (assigned : H.U.Assigned)

include pr ord assigned

/-- Apply the two cut reductions under Hypothesis 5.1.1, using the tempered
character relations at the exchanged parameter for both transfers. -/
theorem of_hypothesis511 (C : Comparisons W) (hh : (L.row.claims C).Hypothesis511 G) :
    H.Conclusion := by
  let D := L.row.transfer G.extension
  let x := G.key ψ
  let z := (H.U.source x le_rfl c).swap
  have ht := (L.row.boundary C G).2.1.mp hh
  have hold : D.ECR1 z.original ∧ D.ECR2 z.original := (ht G le_rfl z.φ z.tempered).1.2
  obtain ⟨hs,hv⟩ := H.signs.star_virtual
  have h1 := pr L.row H.U x le_rfl c H.Y H.principal H.norm H.jac H.ind
  have hp := H.U.principal_of_aubert D x le_rfl c H.Y.transport.inputTrace H.Y.cuts h1
    (H.Y.principalKeys H.haar H.matching) hold.1 (L.presents _ _)
  obtain ⟨cl,he⟩ := endoscopic_of_ordered (L := L.row) (x := x) ord starCatalog swapLabels
    H.M H.coord H.U le_rfl c H.ops.operators.models H.signs.duality H.endoscopy hold.2
  obtain ⟨hpair,hchar,hfree⟩ := localAubert L.row G ψ c H.U H.Y.cuts cl ht assigned hs hv hp
    (H.Y.normalized H.U H.detects) he
  have eq := (localIndex H.ops.endpoint).2.2.2 (L.transfer G.extension) x
  exact ⟨hpair, hchar, ⟨hchar.1, eq.1.mpr hchar.2.1, eq.2.1.mpr hchar.2.2⟩, hfree,
    (H.U.pointPrincipal_iff (L.transfer _) x le_rfl c H.ops.endpoint hv H.Y.cuts).mpr hp,
    cl, (H.U.pointEndoscopic_iff (L.transfer _) x le_rfl c H.ops.endpoint hv cl).mpr he⟩

/-- Only the new character relations in the point supplement require an
endpoint hypothesis. They are at other indices of the same degree. -/
theorem of_hypothesis1104
    (h0 : ∀ I : Index (Quadratic W), I.degree = G.degree → I ≠ G →
      (L.table I.extension).TrivialEndpoint)
    (C : Comparisons W) (hh : (L.row.claims C).Hypothesis1104 G) (h : L.Supplement G) :
    H.Conclusion := by
  have ranges := L.row.boundary C G
  have hp := ranges.1.mp hh
  apply H.of_hypothesis511 pr ord assigned C
  apply ranges.2.1.mpr
  intro I le φ ht
  refine ⟨?_, h.1 I le φ ht⟩
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact (hp.2 I lt φ).1
  by_cases hi : I = G
  · subst I
    exact (hp.1 φ ht).1
  have hc := h.2 I eq hi φ ht
  have e := (localIndex (h0 I eq hi)).2.2.2 (L.transfer _) (I.key φ)
  exact ⟨hc.1, e.1.mp hc.2.1, e.2.1.mp hc.2.2⟩

/-- In simultaneous degree induction the earlier results provide this supplement. -/
theorem of_early (C : Comparisons W) (hb : (L.row.claims C).Below G)
    (hearly : L.row.Early C G) :
    H.Conclusion := by
  have ranges := (L.row.boundary C G).2.2 hb hearly
  exact H.of_hypothesis511 pr ord assigned C ranges.2.2.1

end GeometricData
end Langlands.Endoscopy.Classification.LocalSystem
