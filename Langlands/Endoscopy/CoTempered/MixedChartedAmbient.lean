import Langlands.Endoscopy.CoTempered.MixedChartedKeys
import Langlands.Endoscopy.CoTempered.MixedTerminalSquare

/-! # The positive factors of case (c) from charted keys -/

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
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
universe u g r i o t v k a uc ul m

namespace MixedAmbientFamily

section Statement
open MixedKeyRows

/-- The two GL matchings, existence of a row pair and the signed principal comparison
for every row pair, all at just one pair of keys. -/
def PositiveRows {q : ℕ} [Fact q.Prime] {F : PadicField.{u} q} {E : Extension F}
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (ψW : AdditiveCharacter F E)
    (cor : Correspondence.FullMap.{u,uc,max u ul} (E.asPadicField (p := q)))
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (Jd : B.Duality) {n : ℕ} {d : Fin n → ℕ}
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (a b : Key K) : Prop :=
  GLMatching σ hσ ψW cor J Z a ∧
  GLMatching σ hσ ψW cor J (fun j => swapRep (Z j)) b ∧
  Nonempty (RowPair.{u,uc,ul} σ hσ hc ψW cor Z J a b) ∧
  ∀ P : RowPair.{u,uc,ul} σ hσ hc ψW cor Z J a b,
    ∃ Y : KeyChange.{g,r,i,o,t,v,k,a,u,ul} J (fieldData F E) a b P.β,
      P.β ^ 2 = 1 ∧ J.PrincipalAubert a Jd (J.L a).extendedTheta Y.twisted

set_option maxHeartbeats 1600000 in
/-- The two positive factors in AGIKMS §7.6(c). Use the whole family at `0` and
remove the last member at `s₁`. Both families contain the mixed member. Each
comparison uses its own charts and principal Aubert hypothesis. -/
def ChartedAmbientStatement : Prop :=
  ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m} →
  TerminalSquareStatement.{u,ul,uc} →
  ArthurRowStatement.{u,uc,ul} → MixedOrdinarySwapStatement.{u,uc,ul} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (Jd : B.Duality) {x y : Key K} (p : B.Presentation x)
    (move : A (B.P y).I ≃+ A (B.P x).I)
    {q : ℕ} [Fact q.Prime] {F : PadicField.{u} q} {E : Extension F}
    {lift : Option (QuadraticWeilLift F E)} {dA dG : ℕ}
    {A₀ : ARep nonarchimedean (weilSubgroup F E) dA}
    {G : ARep nonarchimedean (weilSubgroup F E) dG}
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (_hsplit : σ = 1 ↔ lift = none) (ψW : AdditiveCharacter F E)
    (_hinv : ∀ e, ψW (σ e) = ψW e)
    (cor : Correspondence.FullMap.{u,uc,max u ul} (E.asPadicField (p := q)))
    (_hfull : Correspondence.IsFullCorrespondence (E.asPadicField (p := q)) cor)
    (Y₀ : MixedSplit.Family lift A₀ G),
    let s₁ := move.symm (p.component p.flipAll)
    (∀ j, 0 < Y₀.d j) →
    MixedOperators.Shape (Y₀.X Y₀.k.castSucc) →
    ∑ j, Y₀.d j = (J.choice x (move 0)).pos.key.G.degree →
    ∑ j : Fin Y₀.m, Y₀.d j.castSucc = (J.choice x (move s₁)).pos.key.G.degree →
    ∀ {he₀ : (B.P (J.choice y 0).pos.key).group = (B.P (J.choice x (move 0)).pos.key).group}
      {he₁ : (B.P (J.choice y s₁).pos.key).group = (B.P (J.choice x (move s₁)).pos.key).group},
    ∀ {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
      [IsNonarchimedeanLocalField L₀] [CharZero L₀]
      {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
      [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
      [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
      {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
      {St : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q St}
      [SecondCountableTopology (J.gl (J.choice y 0).pos.key).glGroup.X]
      [SecondCountableTopology (connected (B.group (J.choice y 0).pos.key)).X]
      [SecondCountableTopology (J.gl (J.choice x (move 0)).pos.key).glGroup.X]
      [SecondCountableTopology (connected (B.group (J.choice x (move 0)).pos.key)).X]
      (Kc₀ : ChartedKeys σ hσ ψW cor J Y₀.X (J.choice y 0).pos.key
        (J.choice x (move 0)).pos.key he₀ M),
    (∀ P : RowPair.{u,uc,ul} σ hσ hc ψW cor Y₀.X J
        (J.choice y 0).pos.key (J.choice x (move 0)).pos.key,
      J.PrincipalAubert (J.choice y 0).pos.key Jd
        (J.L (J.choice y 0).pos.key).extendedTheta (Kc₀.twisted P.β)) →
    ∀ {L₁ : Type m} [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁]
      [IsNonarchimedeanLocalField L₁] [CharZero L₁]
      {G₁ T₁ : GroupScheme (Spec (CommRingCat.of L₁))}
      [IsAffine G₁.X.left] [LocallyOfFiniteType G₁.X.hom] [IsAffineHom G₁.X.hom]
      [IsAffine T₁.X.left] [LocallyOfFiniteType T₁.X.hom] [IsAffineHom T₁.X.hom]
      {α₁ : G₁ ≅ G₁} {Q₁ : Source α₁} {E₁ : Auxiliary (Iso.refl T₁) (Iso.refl T₁)}
      {St₁ : Stable E₁} {N₁ : NormData α₁ (Iso.refl T₁)} {M₁ : MatchingData N₁ Q₁ St₁}
      [SecondCountableTopology (J.gl (J.choice y s₁).pos.key).glGroup.X]
      [SecondCountableTopology (connected (B.group (J.choice y s₁).pos.key)).X]
      [SecondCountableTopology (J.gl (J.choice x (move s₁)).pos.key).glGroup.X]
      [SecondCountableTopology (connected (B.group (J.choice x (move s₁)).pos.key)).X]
      (Kc₁ : ChartedKeys σ hσ ψW cor J (fun j : Fin Y₀.m => Y₀.X j.castSucc)
        (J.choice y s₁).pos.key (J.choice x (move s₁)).pos.key he₁ M₁),
    (∀ P : RowPair.{u,uc,ul} σ hσ hc ψW cor
        (fun j : Fin Y₀.m => Y₀.X j.castSucc) J
        (J.choice y s₁).pos.key (J.choice x (move s₁)).pos.key,
      J.PrincipalAubert (J.choice y s₁).pos.key Jd
        (J.L (J.choice y s₁).pos.key).extendedTheta (Kc₁.twisted P.β)) →
    PositiveRows σ hσ hc ψW cor J Jd Y₀.X (J.choice y 0).pos.key
      (J.choice x (move 0)).pos.key ∧
    PositiveRows σ hσ hc ψW cor J Jd (fun j : Fin Y₀.m => Y₀.X j.castSucc)
      (J.choice y s₁).pos.key (J.choice x (move s₁)).pos.key

end Statement

end MixedAmbientFamily

end Langlands.Endoscopy.CoTempered
