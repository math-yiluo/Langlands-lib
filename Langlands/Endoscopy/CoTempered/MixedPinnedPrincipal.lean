import Langlands.Endoscopy.CoTempered.MixedCoordinateChange
import Langlands.Endoscopy.CoTempered.MixedChartedSign
import Langlands.Endoscopy.CoTempered.MixedSourceStandard
import Langlands.Endoscopy.CoTempered.MixedImageFactors

/-! # Principal transfer from a single pinned GL comparison -/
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
universe u uc l t v k i g r o a m w ul n
open TwistedAubert MixedSourceLevis MixedAmbientFamily
namespace MixedKeyRows.ChartedKeys.Realization
set_option maxHeartbeats 5600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {nn : ℕ} {d : Fin nn → ℕ}
  {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K}
variable {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
  [IsNonarchimedeanLocalField L₀] [CharZero L₀]
  {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
  [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
  [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
  {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)} {S : Stable E₀}
  {N : NormData α (Iso.refl T₀)}
variable {D : PacketTable.Transfers.{t,v,k,i,u,max (u+1) r,o,a} B}
    {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)} {a b : Key K}
    {hg : (B.P a).group = (B.P b).group} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    {Kc : ChartedKeys σ hσ ψW c D X a b hg M}
    {hc : letI := (fieldData F E).topology; Continuous σ} {P : RowPair σ hσ hc ψW c X D a b}

/-- Ordinary parabolic geometry and matrix rays only at the pinned realization
of a single row pair, for the specified operator models. -/
structure MatrixData (A : Kc.Realization P) (models : B.Models) where
  O : D.OrderedCuts a 0
  e : O.rows.Relabel (D.packetRows a 0)
  reductive : IsConnectedReductive T₀
  induction : models.Induction a 0 O.ambient
  ordinary : ∀ q ∈ standard a.G, StandardCut (O.ordinaryChart e q) L₀
  conjugate : ∀ q ∈ standard a.G,
    ConjugateCuts (O.ordinaryChart e q) (O.ordinaryChart e (mate a.G q))
  cut : ∀ s, reflect s = s → CutLevi (A.Y.Y.atSource A.Y.groupIndex) s
  matrix : MatrixRays (Z := O) (e := e) M Kc.C Kc.J cut

namespace MatrixData
variable {A : Kc.Realization P} {models : B.Models}
    (U : A.MatrixData models)
    (standardCuts : MixedSourceStandardStatement.{u,max (u+1) r})
    (conjugation : MixedSourceConjugationStatement.{u,max (u+1) r})
    (rays : MixedMatrixRaysStatement.{t,v,k,i,u,max (u+1) r,o,a,u,l})
    (geometry : MixedSourceGeometryStatement.{t,v,k,i,u,max (u+1) r,o,a,u,l})
    (unique : ChartedSignStatement.{u,uc,l,t,v,k,i,u,max (u+1) r,o,a,u})
    (square : TerminalSquareStatement.{u,l,uc})

include U standardCuts conjugation rays geometry

/-- Use the source complex in its prescribed coordinates throughout. -/
theorem principal :
    D.PrincipalAubert a (B.duality models) (D.L a).extendedTheta A.Y.twisted := by
  have h := (geometry A.Y M Kc.C Kc.J Kc.uses U.reductive A.involutive).2
  have ordinary := fun q (hq : q ∈ standard a.G) =>
    standardCuts _ L₀ (U.ordinary q hq)
  have pair := fun q (hq : q ∈ standard a.G) =>
    conjugation _ _ (U.conjugate q hq) (ordinary q hq).1
  exact (h models U.O U.e U.cut U.induction (fun q hq π => (pair q hq π).1)
    (fun q hq π => (pair q hq π).2) (fun q hq => (ordinary q hq).2)
    (rays (Z := U.O) (e := U.e) M Kc.C Kc.J U.cut U.matrix)).2

include unique in
/-- All row pairs in these charts have the same principal identity. -/
theorem charted (P' : RowPair.{u,uc,l} σ hσ hc ψW c X D a b) :
    D.PrincipalAubert a (B.duality models) (D.L a).extendedTheta (Kc.twisted P'.β) := by
  rw [unique hc Kc P' P, ← A.twisted]
  exact U.principal standardCuts conjugation rays geometry

include unique square in
/-- One pinned calculation suffices for the positive-row hypothesis. -/
theorem positive : PositiveRows.{u,u,max (u+1) r,i,o,t,v,k,a,uc,l}
    σ hσ hc ψW c D (B.duality models) X a b := by
  refine ⟨Kc.src.glMatching, Kc.tgt.glMatching, ⟨P⟩, fun P' => ?_⟩
  refine ⟨(Kc.realize P').Y, P'.β_sq square, ?_⟩
  rw [(Kc.realize P').twisted]
  exact U.charted standardCuts conjugation rays geometry unique P'

include square in
/-- A single factor on the invariant image needs no other row comparison. -/
theorem input (ha : D.ECR1 a) (hb : D.ECR1 b) (pr : MixedImageFactors.Projected D a) :
    MixedImageFactors.Input.{t,v,k,i,u,max (u+1) r,o,a,u,l} D (B.duality models)
      (fieldData F E) a b P.β :=
  .inr ⟨P.β_sq square, ha, hb, pr, A.Y, U.principal standardCuts conjugation rays geometry⟩

end MatrixData
end MixedKeyRows.ChartedKeys.Realization
end Langlands.Endoscopy.CoTempered
