import Langlands.Endoscopy.CoTempered.MixedSourceConnected
import Langlands.Endoscopy.CoTempered.MixedSourceExtension
import Langlands.Endoscopy.CoTempered.MixedSourceCharted

/-! # Geometric Aubert operators at the mixed source -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
open TwistedAubert MixedSourceLevis MixedKeyRows
universe u r i o t v k a uc ul
set_option maxHeartbeats 4800000

namespace MixedSourceLevis

/-- Match ordinary labels with the parabolics of the operator used by the packet table.
At a positive full orthogonal group also specify the rational standard coordinates. -/
inductive OperatorLabels {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} {D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a}}
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀] [IsNonarchimedeanLocalField L₀]
    (T : B.GeometricOperators.{t,v,k,i,u,r,o,u} L₀) {x : Key K}
    (O : D.OrderedCuts x 0) (e : O.rows.Relabel (D.packetRows x 0)) : Prop where
  | rational (h : B.C.kind (B.P x).group ≠ .evenO)
      (j : ↥(standard x.G) ≃ Finset (T.chart _ h).Roots)
      (rank : ∀ q : ↥(standard x.G), splitRank x.G q.val =
        LocalGroup.ConnectedSystem.exponent (T.chart _ h).centerRank (j q))
      (cuts : ∀ q : ↥(standard x.G), OnChart (T.chart _ h) (T.equiv _ h)
        (O.ordinaryChart e q.val) (j q)) : OperatorLabels T O e
  | extension (h : B.C.kind (B.P x).group = .evenO) (hpos : 0 < (B.index (B.P x).group).degree)
      (j : ↥(standard x.G) ≃ Finset (T.extension _ h hpos).Roots)
      (rank : ∀ q : ↥(standard x.G),
        letI := (T.extension _ h hpos).nonarch
        splitRank x.G q.val = (T.extension _ h hpos).data.z + (j q).card)
      (action : ∀ q : ↥(standard x.G),
        letI := (T.extension _ h hpos).nonarch
        j ⟨mate x.G q.val, mate_mem x.G q.property⟩ =
        (j q).map (T.extension _ h hpos).data.F.a.toEmbedding)
      (cuts : ∀ q : ↥(standard x.G),
        letI := (T.extension _ h hpos).nonarch
        let P := O.ordinaryChart e q.val
        let S := (T.extension _ h hpos).data
        P.P = S.P (j q) ∧ P.M = S.M (j q) ∧ P.U = S.U (j q))
      (std : ∀ q ∈ standard x.G, StandardCut (O.ordinaryChart e q) L₀) : OperatorLabels T O e

end MixedSourceLevis

/-- Source comparisons with the geometric operator duality on the same charts
that carry the local partners for marked and unmarked keys. -/
def MixedSourceOperatorsStatement : Prop :=
  ∀ (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} {D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a}}
    {nn : ℕ} {d : Fin nn → ℕ} {Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    {a b : Key K} {hg : (B.P a).group = (B.P b).group}
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {S : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (C : ChartedKeys R.σ R.square R.ψ R.c D Z a b hg M)
    (T : B.GeometricOperators.{t,v,k,i,u,r,o,u} L₀) (J : B.Duality)
    (O : D.OrderedCuts a 0) (e : O.rows.Relabel (D.packetRows a 0)),
    J = B.duality T.operators.models → IsConnectedReductive T₀ → OperatorLabels T O e →
    (∀ P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b,
      let X := (hK R.continuous C P).choose
      ∃ cut : ∀ s, reflect s = s → CutLevi (X.Y.atSource X.groupIndex) s,
        RationalRays (Z := O) (e := e) M C.C C.J cut) →
    MixedAllCharts.Charted.{u,u,max (u+1) r,i,o,t,v,k,a,uc,ul,u,u}
      hK R D J Z a b ∧
    ∀ marked, MixedAllMatching.Germs.{u,u} M marked →
      MixedAllMatching.AtKeys.{u,u,max (u+1) r,i,o,t,v,k,a,uc,ul,u,u}
        hK R D J marked Z a b

#check MixedSourceOperatorsStatement
end Langlands.Endoscopy.CoTempered
