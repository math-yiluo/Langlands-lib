import Langlands.Endoscopy.CoTempered.MixedAllMatching
import Langlands.Endoscopy.CoTempered.MixedSourceGeometry
import Langlands.Endoscopy.CoTempered.MixedSourceConjugation

/-! # Source geometry for the charted families in the mixed comparison -/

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
universe u g r i o t v k a uc ul
set_option maxHeartbeats 4800000

/-- Give the input to the charted comparison using the norm chambers at the
source of each change, with one ordinary model across the row pairs. -/
def MixedSourceChartedStatement : Prop :=
  ∀ (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,max g r,o,a,u})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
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
    (A : B.Models) (O : D.OrderedCuts a 0) (e : O.rows.Relabel (D.packetRows a 0)),
    IsConnectedReductive T₀ → A.Induction a 0 O.ambient →
    (∀ q ∈ standard a.G, PreservesLength (O.ordinaryChart e q)) →
    (∀ q ∈ standard a.G,
      ConjugateCuts (O.ordinaryChart e q) (O.ordinaryChart e (mate a.G q))) →
    (∀ q ∈ standard a.G, (O.ordinaryChart e q).levi.ReductivePoints L₀) →
    (∀ P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b,
      let X := (hK R.continuous C P).choose
      ∃ cut : ∀ s, reflect s = s → CutLevi (X.Y.atSource X.groupIndex) s,
        RationalRays (Z := O) (e := e) M C.C C.J cut) →
    MixedAllCharts.Charted.{u,g,max g r,i,o,t,v,k,a,uc,ul,u,max g u}
      hK R D (B.duality A) Z a b ∧
    ∀ marked, MixedAllMatching.Germs.{u,max g u} M marked →
      MixedAllMatching.AtKeys.{u,g,max g r,i,o,t,v,k,a,uc,ul,u,max g u}
        hK R D (B.duality A) marked Z a b

#check MixedSourceChartedStatement
end Langlands.Endoscopy.CoTempered
