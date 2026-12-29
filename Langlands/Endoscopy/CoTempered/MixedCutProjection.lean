import Langlands.Endoscopy.CoTempered.MixedLinearCut
import Langlands.Endoscopy.CoTempered.StarPresentationCounts

/-! # Reading a linear cut in a classical group presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open AllFieldBZ AllFieldBZ.LocalFieldPackage.TopologicalData Induction
open MixedLinearCut MixedTwoStages
universe t v k i g o
set_option maxHeartbeats 1600000
namespace MixedCutProjection

/-- Match the presentation to the full listed parabolic in the same coordinates.
The action on the residual factor is specified before any choice of packet member. -/
def Matches {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,0,o} K} {H M : B.C.G} {E : Type} [Field E] [TopologicalSpace E]
    {l : ℕ} (L : TableLevi B E H M l) (π : SmoothRep.{0,0,0} ℂ (GeneralLinear l E))
    {N : Type g} [Group N] [TopologicalSpace N]
    (A : ParabolicModel (B.Y.group H).X (N × (B.Y.group M).X))
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (θ : Representation ℂ N Z) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  let a := L.equiv.toMonoidHom.comp L.decomp.projection
  let μ := inductionCharacter L.U L.P L.closed L.decomp.le_normalizer
  ∃ h : L.P ≤ A.P,
    let e := Subgroup.inclusion h
    (∀ z, A.half.toMonoidHom (e z) = μ.toMonoidHom z) ∧
    (∀ z, (A.project (e z)).2 = (a z).2) ∧
    StarPairColumn.Along θ π.representation (fun z => (A.project (e z)).1) (fun z => (a z).1)
end MixedCutProjection

/-- A chart and an identification of the full linear factor give the endpoint
projection for any specified realizations of the two segment heads. -/
def MixedCutProjectionStatement : Prop :=
  MixedLinearCutStatement →
  ∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData),
    letI := T.topology
    ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
      {B : PacketTable.{t,v,k,i,g,0,o} K} {H J M : B.C.G}
      (Δ : Segment.{0,0} T) (q : ℕ) (hq : 0 < q) (hl : q < Δ.length)
      {n m : ℕ} (hn : (Δ.terminal q hl).degree = n) (hm : (Δ.initial q hq).degree = m)
      (P : TableLevi B F.Carrier H J n) (Q : TableLevi B F.Carrier J M m)
      (L : TableLevi B F.Carrier H M Δ.degree)
      (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier))
      (X : SmoothRep.{0,0,0} ℂ (GeneralLinear n F.Carrier))
      (Y : SmoothRep.{0,0,0} ℂ (GeneralLinear m F.Carrier))
      {N : Type g} [Group N] [TopologicalSpace N]
      (A : ParabolicModel (B.Y.group H).X (N × (B.Y.group M).X))
      {Z : Type} [AddCommGroup Z] [Module ℂ Z] (θ : Representation ℂ N Z),
      T.IsSegmentHead Δ π → T.IsSegmentHead (Δ.terminal q hl) (hn.symm ▸ X) →
      T.IsSegmentHead (Δ.initial q hq) (hm.symm ▸ Y) →
      Chart (hn.symm ▸ P) (hm.symm ▸ Q) L
        (MixedNestedExchange.block T (cuts T Δ q hq hl) (sum T Δ q hq hl)) →
      MixedCutProjection.Matches L π A θ →
      CompactSpace (LeftQuotient Q.P) ∧ MixedEndpointStages.Projection P Q X Y A θ

#check MixedCutProjectionStatement
end Langlands.Endoscopy.CoTempered
