import Langlands.Endoscopy.Classification.LocalAubertSource
import Langlands.Endoscopy.Classification.LocalTransportLevi
import Langlands.Endoscopy.CoTempered.MixedChartedKeys

/-! # The principal Aubert comparison in the charts of a mixed row pair -/

noncomputable section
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
universe u uc l t v k i g r o a m z

namespace MixedComparisonKeys.KeyChange

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {p : ℕ} [Fact p.Prime] {Q : PadicField.{u} p} {H : Q.TopologicalData}
    {a b : Key K} {β : ℂ} (X : KeyChange.{g,r,i,o,t,v,k,a,u,l} D H a b β)

include X in
/-- Equal parameter groups give equal group indices for the two keys. -/
theorem groupIndex : a.G = b.G :=
  (B.group_eq a).symm.trans ((congrArg B.index X.hg).trans (B.group_eq b))

/-- The six Levi hypotheses of the principal transfer calculation, imposed on the
actual complex with both charts set to the source chart. -/
def HasSourceLevis (Jd : B.Duality) : Prop :=
  ∃ L : TransportLevis.{t,v,k,i,g,r,o,a,u,l,z} (X.Y.atSource X.groupIndex),
    L.TwistedInduction ∧ L.Induction ∧ L.Descent ∧ L.Jacquet ∧ L.Signs ∧ L.Dual Jd

/-- Xu's principal identity at the source of a key change. -/
theorem principal_of_levis (hXu : TransportXuStatement.{t,v,k,i,g,r,o,a,u,l,z})
    (Jd : B.Duality) (h : X.HasSourceLevis.{u,l,t,v,k,i,g,r,o,a,z} Jd) :
    D.PrincipalAubert a Jd (D.L a).extendedTheta X.twisted := by
  obtain ⟨L, ht, hi, hd, hj, hs, hu⟩ := h
  have hp := hXu D (X.Y.atSource X.groupIndex) Jd L ht hi hd hj hs hu
  have hcuts : (X.Y.atSource X.groupIndex).cuts = X.twisted :=
    funext (X.Y.atSource_cuts X.groupIndex X.haar)
  rwa [X.Y.atSource_inputTrace, hcuts] at hp

end MixedComparisonKeys.KeyChange

namespace MixedKeyRows

set_option maxHeartbeats 1000000 in
/-- For each pair of charted rows, Levi data at the source of the charted change
suffice for the principal Aubert identity with the chart-transported sign. -/
def ChartedPrincipalStatement : Prop :=
  ∀ (hK : ChartedKeyChangeStatement.{u,uc,l,t,v,k,i,g,r,o,a,m}),
  TransportXuStatement.{t,v,k,i,g,r,o,a,u,l,z} →
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    (hc : letI := (fieldData F E).topology; Continuous σ) {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
    {nn : ℕ} {d : Fin nn → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {a b : Key K} {hg : (B.P a).group = (B.P b).group}
    {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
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
    (Kc : ChartedKeys σ hσ ψW c D X a b hg M) (P : RowPair σ hσ hc ψW c X D a b),
    ∀ Jd : B.Duality,
      KeyChange.HasSourceLevis.{u,l,t,v,k,i,g,r,o,a,z} (hK hc Kc P).choose Jd →
      D.PrincipalAubert a Jd (D.L a).extendedTheta (Kc.twisted P.β)

end MixedKeyRows
end Langlands.Endoscopy.CoTempered
