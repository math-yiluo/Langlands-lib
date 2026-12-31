import Langlands.Endoscopy.CoTempered.MixedSourceOperators
import Langlands.Endoscopy.CoTempered.MixedSourceMatching
import Langlands.Endoscopy.CoTempered.MixedImageFactors

/-! # Charted transfer and detection on the principal image -/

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
open MixedPrincipalImage
universe u r i o t v k a uc ul j
set_option maxHeartbeats 5000000

/-- Lift the projected tests at the source and all GL tests at a marked
 target. The involution hypothesis applies only to the detecting assertion. -/
def MixedImageOperatorsStatement : Prop :=
  MixedPrincipalImage.ChartStatement.{t,v,k,i,u,max (u+1) r,o,a,u,u} →
  LateComponentTraceStatement.{u,max (u+1) r,max (u+1) r} →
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
    (O : D.OrderedCuts a 0) (e : O.rows.Relabel (D.packetRows a 0))
    [(B.group a).haar.Regular] (A : (B.group a).ComponentChoice)
    (τ : Equiv.Perm (N.rows E₀)) (c : rationalPoints T₀ ≃ₜ* rationalPoints T₀)
    (coh : S.Coherent) (cen : S.CentralMeasures) (tor : S.TorusMeasures)
    {Y : Type u} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    (params : (MixedSourceMatching.localData M coh cen tor).Parameters Y) (marked : Prop),
    J = B.duality T.operators.models → IsConnectedReductive T₀ → OperatorLabels T O e →
    (∀ P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b,
      let X := (hK R.continuous C P).choose
      ∃ cut : ∀ s, reflect s = s → CutLevi (X.Y.atSource X.groupIndex) s,
        RationalRays (Z := O) (e := e) M C.C C.J cut) →
    Symmetry M τ c → (∀ z, C.J.e (c z) = act A (C.J.e z)) →
    MixedSourceMatching.Reverse.{u,j,u} params τ → (marked → params.Covered.{u,j,u}) →
    MixedAllCharts.Charted.{u,u,max (u+1) r,i,o,t,v,k,a,uc,ul,u,u} hK R D J Z a b ∧
    MixedImageFactors.Projected D a ∧
    (marked → MixedAllSource.FromGL D b ∧
      (Function.Involutive (rationalPoints.mapEquiv α) → D.ECR1 b →
        MixedFactorSign.Nonvanishing D b))

#check MixedImageOperatorsStatement
end Langlands.Endoscopy.CoTempered
