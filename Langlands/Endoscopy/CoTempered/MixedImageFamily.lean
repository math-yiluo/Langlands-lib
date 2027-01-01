import Langlands.Endoscopy.CoTempered.MixedImageOperators
import Langlands.Endoscopy.CoTempered.MixedImageCharts
import Langlands.Endoscopy.CoTempered.MixedAllScope

/-! # Family comparison from the distinct geometric rows -/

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
open MixedPrincipalImage MixedAmbientFamily MixedComparisonKeys MixedAllSource
universe u r i o w t v k a l uc ul n j
set_option maxHeartbeats 6400000

namespace MixedImageFamily

/-- Rational charts for the prescribed geometric operators, with local descent
on the invariant image and the full forward cover only at a marked target. -/
inductive AtKeys (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} (D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a})
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    (T : B.GeometricOperators.{t,v,k,i,u,r,o,u} L₀) (marked : Prop)
    {nn : ℕ} {d : Fin nn → ℕ} (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (a b : Key K) : Prop where
  | charts {hg : (B.P a).group = (B.P b).group}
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
    (O : D.OrderedCuts a 0) (e : O.rows.Relabel (D.packetRows a 0))
    [(B.group a).haar.Regular] (A : (B.group a).ComponentChoice)
    (τ : Equiv.Perm (N.rows E₀)) (c : rationalPoints T₀ ≃ₜ* rationalPoints T₀)
    (coh : S.Coherent) (cen : S.CentralMeasures) (tor : S.TorusMeasures)
    {Y : Type u} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    (params : (MixedSourceMatching.localData M coh cen tor).Parameters Y)
    (ht : IsConnectedReductive T₀) (labels : OperatorLabels T O e)
    (geom : ∀ P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b,
      let X := (hK R.continuous C P).choose
      ∃ cut : ∀ s, reflect s = s → CutLevi (X.Y.atSource X.groupIndex) s,
        RationalRays (Z := O) (e := e) M C.C C.J cut)
    (sym : Symmetry M τ c) (align : ∀ z, C.J.e (c z) = act A (C.J.e z))
    (rev : MixedSourceMatching.Reverse.{u,j,u} params τ) (fwd : marked → params.Covered.{u,j,u})
    (hinv : marked → Function.Involutive (rationalPoints.mapEquiv α)) : AtKeys hK R D T marked Z a b

section
variable (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u})
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,u,max (u+1) r,o,a} V}
    {Λ : Type l} {S : StandardModules.{u,max (u+1) r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,u,max (u+1) r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,u,max (u+1) r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    (T : MixedAllMove.Data P)
    {X : StarData.{u,u,max (u+1) r,i,o}} (E : MixedGamma.Expansion c.X C X)
    (M : StarFieldModels (c.X.D.factors.place c.T.base) (L.table K))
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    (ops : (L.table K).GeometricOperators.{t,v,k,i,u,r,o,u} L₀)
local notation "D₀" => L.transfer K
local notation "s₁" => T.move.symm (P.p.component P.p.flipAll)

/-- Only pairs distinct from both marked sources need separate local solutions. -/
structure DistinctRows where
  ctx : MixedOperators.RowContext.{u,uc,ul} c.X.D.factors.F c.X.D.factors.E
  lift : ctx.lift = c.X.D.factors.lift
  rows : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
    AtKeys.{u,r,i,o,t,v,k,a,uc,ul,j} hK ctx D₀ ops True Y.X
      ((D₀).choice P.y 0).pos.key ((D₀).choice P.x (T.move 0)).pos.key ∧
    AtKeys.{u,r,i,o,t,v,k,a,uc,ul,j} hK ctx D₀ ops True
      (fun j : Fin Y.m => Y.X j.castSucc) ((D₀).choice P.y s₁).pos.key ((D₀).choice P.x (T.move s₁)).pos.key
  other : ∀ x y, MixedAllDistinct.Other T x y →
    ∃ (n : ℕ) (e : Fin n → (L.table K).C.Block), Finset.univ.val.map e = ((L.table K).P x).blocks ∧
      AtKeys.{u,r,i,o,t,v,k,a,uc,ul,j} hK ctx D₀ ops False (fun j => M.rep (e j)) x y

end

/-- Results needed to convert local geometry into a uniform comparison. -/
structure Lemmas : Prop where
  operators : MixedImageOperatorsStatement.{u,r,i,o,t,v,k,a,uc,ul,j}
  chart : MixedPrincipalImage.ChartStatement.{t,v,k,i,u,max (u+1) r,o,a,u,u}
  trace : LateComponentTraceStatement.{u,max (u+1) r,max (u+1) r}
  reducible : CompleteReducibilityStatement.{u}
  hat : MixedHattedStatement.{u,u,max (u+1) r,i,o,w,t,v,k}
  results : MixedImageCharts.Results.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,uc,ul,n,u}
  family : MixedImageChartsStatement.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,uc,ul,n,u,u}

end MixedImageFamily
open MixedImageFamily

/-- Construct one comparison with the given component map and duality.
Its factors work for every expansion on the same chain. -/
def MixedImageFamilyStatement : Prop :=
  ∀ (_lem : Lemmas.{u,r,i,o,w,t,v,k,a,l,uc,ul,n,j})
    (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u})
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,u,max (u+1) r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{u,max (u+1) r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,u,max (u+1) r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,u,max (u+1) r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    {T : MixedAllMove.Data P} {U : (L.table K).AubertFamily.{t,v,k,i,u,max (u+1) r,o,n} G.degree}
    {X : StarData.{u,u,max (u+1) r,i,o}} {E : MixedGamma.Expansion c.X C X}
    (M : StarFieldModels (c.X.D.factors.place c.T.base) (L.table K))
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    (ops : (L.table K).GeometricOperators.{t,v,k,i,u,r,o,u} L₀)
    (A : (L.table K).TensorCatalog M.rep) (line : W → A.T),
    (∀ z, A.shape (I.block z) = (line z.1,z.2)) →
    C.CaseC → (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
    MixedAllWeights.Comparison M U.R → MixedAllAlign.Aligned T G → U.Assigned → U.Star →
    U.J = (L.table K).duality ops.operators.models → AtZero U.J →
    MixedAllCommon.ModelsAt U.J ops.operators.models P.y P.x T.hG →
    MixedAllCommon.Geometry (L.transfer K) ops.operators.models P.y P.x T.move →
    SimConj (fun t => (E.A.val t).val) (arthurBlock (c.blocks.weilFamily.rep C.ρ) (C.d - 1).toPNat' 2) →
    DistinctRows.{u,r,i,o,w,t,v,k,a,l,uc,ul,j} hK T E M ops →
    ∃ Q : MixedPairing.Comparison (L.transfer K) P.y P.x, Q.move = T.move ∧
      (∀ π, HEq (Q.dual π) (U.J.dual _ π)) ∧ Q.sign = U.J.sign _ ∧
      ∀ {X' : StarData.{u,u,max (u+1) r,i,o}} (E' : MixedGamma.Expansion c.X C X'),
        Nonempty (MixedBranch.Factors.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,uc,ul}
          (p := P.p) (hρ := hρ) (hg := hg) E' Q)

#check AtKeys
#check DistinctRows
#check MixedImageFamilyStatement
end Langlands.Endoscopy.CoTempered
