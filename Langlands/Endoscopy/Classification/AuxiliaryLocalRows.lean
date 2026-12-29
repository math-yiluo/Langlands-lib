import Langlands.Endoscopy.Classification.AuxiliaryTwist
import Langlands.Endoscopy.Classification.ComponentCoStage

/-! # Auxiliary rows from the early local comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket CoTempered
open scoped Classical PadicField.CanonicalLocalField
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o a t l b m d e
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- Local data through the auxiliary degree. Assignment on the intersection
with the tempered range is left to the comparison on overlap tests. -/
structure LocalSystem.AuxiliaryInput (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (C : Comparisons W) (G : Index (Quadratic W)) : Prop where
  below : (L.row.componentClaims C).Below G
  early : L.row.ComponentEarly C G
  tests : L.row.TemperedGeneratorTests G
  spans : L.row.OverlapSpans G
  pairings : StarTablePairings L.row G
  geometry : ∃ (P : StarPlace.{t,u} W)
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree),
    L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F ∧ (F G.extension).AssignedOutside

/-- The auxiliary table and point transfer come from the same local system. -/
def PacketTable.Transfers.Early {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g (t+1) r,o} K}
    (D : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a}) (x : Key K) : Prop :=
  ∃ (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W) (C : Comparisons W)
    (h : L.table K = B), (h ▸ L.transfer K : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a}) = D ∧
    L.AuxiliaryInput.{u,v,w,i,g,r,o,a,t,l,b,m,d} C x.G

/-- Tameness supplies the co-tempered parameter. The local component and
geometric steps give a single dual row, its tempered action and both point
character relations at the given auxiliary transfer. -/
def AuxiliaryLocalRowsStatement : Prop :=
  (∀ {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N) {I : Subgroup P.key.G.Weil},
    P.TameAt I → P.key.G.CoTempered P.key.ψ) ∧
  (LocalSystem.PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l} →
   OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l} →
   ∀ {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,max g (t+1) r,o} s k N) {I : Subgroup P.key.G.Weil},
    P.TameAt I → ∀ D : P.table.Transfers.{u,v,w,i,g,max g (t+1) r,o,a},
    D.Early.{u,v,w,i,g,r,o,a,t,l,b,m,d} P.key →
    ∃ R : P.DualRow.{u,v,w,i,g,max g (t+1) r,o,e,l},
      R.row.swap.SourceAction R.U.J ∧ D.PointECR1 P.key ∧ D.PointECR2 P.key)

end Langlands.Endoscopy.Classification
