import Langlands.Endoscopy.CoTempered.MixedOrderField
import Langlands.Endoscopy.CoTempered.MixedHeadExtension
import Langlands.Endoscopy.CoTempered.MixedAllWeights
import Langlands.Endoscopy.CoTempered.MixedAllOperators
import Langlands.Endoscopy.CoTempered.MixedLeviFibers
import Langlands.Endoscopy.CoTempered.MixedAllReflection
import Langlands.Endoscopy.CoTempered.MixedAllGeometry
import Langlands.Endoscopy.CoTempered.MixedAllMatching
import Langlands.Endoscopy.CoTempered.MixedAllDistinct
import Langlands.LocalField.PadicBridge

/-! # The enlarged mixed comparison in the common field -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllScope
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable MixedAmbientFamily MixedComparisonKeys MixedKeyRows MixedAllSource
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped Classical
universe u g r i o w t v k a l uc ul n m z
open MainDiagram
set_option maxHeartbeats 6400000
section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {H : StarPlace.{u,t} V} (M : StarFieldModels H B)

/-- Local matches towards GL on an unmarked list. -/
def LocalOrdered (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    (R : MixedOperators.RowContext.{u,uc,ul} H.F H.E)
    (D : B.Transfers.{t,v,k,i,g,r,o,a}) (J : B.Duality) (x y : Key K) : Prop :=
  ∃ (n : ℕ) (e : Fin n → B.C.Block), Finset.univ.val.map e = (B.P x).blocks ∧
    MixedAllMatching.AtKeys.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J False (fun j => M.rep (e j)) x y
end

section
variable (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    (T : MixedAllMove.Data P) (U : (L.table K).AubertFamily.{t,v,k,i,g,r,o,n} G.degree)
    {X : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion c.X C X)
    (M : StarFieldModels (c.X.D.factors.place c.T.base) (L.table K))
local notation "D₀" => L.transfer K
local notation "s₁" => T.move.symm (P.p.component P.p.flipAll)

/-- Only pairs distinct from both marked sources need separate local solutions. -/
structure DistinctRows where
  ctx : MixedOperators.RowContext.{u,uc,ul} c.X.D.factors.F c.X.D.factors.E
  lift : ctx.lift = c.X.D.factors.lift
  rows : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
    MixedAllMatching.AtKeys.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J True Y.X
      ((D₀).choice P.y 0).pos.key ((D₀).choice P.x (T.move 0)).pos.key ∧
    MixedAllMatching.AtKeys.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J True
      (fun j : Fin Y.m => Y.X j.castSucc) ((D₀).choice P.y s₁).pos.key ((D₀).choice P.x (T.move s₁)).pos.key
  other : ∀ x y, MixedAllDistinct.Other T x y →
    LocalOrdered.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} M hK ctx D₀ U.J x y

end

open MixedEndpoint MixedPlane MixedTableScope MixedComponentSelectionTable
open PacketCoordinates
open scoped PadicField.CanonicalLocalField
universe h b f q

/-- The comparison results used on the common field and its smaller groups. -/
structure Lemmas : Prop where
  charts : MixedAllCharts.AllChartsStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,m,z}
  keys : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m}
  chartLemmas : MixedAllCharts.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,z}
  source : AllSourceStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}
  common : MixedAllCommon.AllCommonStatement.{u,g,r,i,o,w,t,v,k,a,l}
  commonLemmas : MixedAllCommon.Lemmas.{g,r,i,o,t,v,k,a}
  hat : MixedHattedStatement.{u,g,r,i,o,w,t,v,k}
  reducible : CompleteReducibilityStatement.{u}
  catalog : MixedAllCatalog.AllCatalogStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,m,z}
  move : MixedAllMove.AllMoveStatement.{u,g,r,i,o,w,t,v,k,a,l}
  align : MixedAllAlign.AllAlignStatement.{u,g,r,i,o,w,t,v,k,a,l,u}
  range : MixedAllRange.AllRangeStatement.{u,g,r,i,o,w,t,v,k,a,l}
  fibers : MixedLeviFibersStatement.{t,v,k,i,g,r,o,a}
  geometryLemmas : MixedAllGeometry.Lemmas.{t,v,k,i,g,r,o,a,u,z}
  geometry : MixedAllGeometry.AllGeometryStatement.{t,v,k,i,g,r,o,a,u,z}
  matching : MixedAllMatching.AllMatchingStatement.{u,g,r,i,o,t,v,k,a,uc,ul,m,z}
  distinct : MixedAllDistinct.AllDistinctStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,m,z,u}
  determinant : MixedAllDeterminant.AllDeterminantStatement.{t,v,k,i,g,r,o,a}
  reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,g,r,o,a,f,q}

/-- At good type the ordered cuts and the local principal charts provide the
comparison source with the selected duality and the prescribed generator. -/
def AllScopeStatement : Prop :=
  ∀ (lem : Lemmas.{u,g,max g (u+1) r,i,o,w,t,v,k,a,l,uc,ul,n,m,z,f,q})
    (_operators : MixedAllOperators.AllOperatorsStatement.{t,v,k,i,g,r,o,u})
    {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g (u+1) r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g (u+1) r,l} Λ} {W : Type w} [DecidableEq W]
    (A : StarCommonField.{u,g,max g (u+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    (B : (L.table G.extension).TensorCatalog A.M.rep)
    {c : StarPacketCase.{u,g,max g (u+1) r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope.{u,g,max (u+1) r,i,o,t,v,k,a,l} L G (A.domain (L.ops G.extension)))} {C : StarChain c.X.φ₀ c.X.p₀}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C id rfl rfl)}
    {U : (L.table G.extension).AubertFamily.{t,v,k,i,g,max g (u+1) r,o,n} G.degree}
    (_hc : C.CaseC)
    (_comp : MixedAllWeights.Comparison A.M U.R)
    (_shape : ∃ line : W → B.T, ∀ z, B.shape (I.block z) = (line z.1,z.2))
    (flip : I.flip = B.exchange)
    (_hp : L.PacketInput G) (hr : StandardRange (L.table G.extension)) (_coords : PacketCoordinates (L.table G.extension))
    (_choices : (L.transfer G.extension).WeilChoices A.M.rep P.x.G)
    (_assigned : U.Assigned) (_star : U.Star)
    (ops : (L.table G.extension).GeometricOperators.{t,v,k,i,g,r,o,u} A.P.F.Carrier)
    (_hj : U.J = (L.table G.extension).duality ops.operators.models)
    (_point : ∀ H, (L.table G.extension).C.kind H ≠ .evenO →
      ((L.table G.extension).index H).degree = 0 → Subsingleton ((L.table G.extension).Y.group H).X)
    (_regular : ∀ q : Key G.extension, q.G.degree ≤ G.degree → q.G.Tempered q.ψ →
      (L.table G.extension).C.kind ((L.table G.extension).P q).group = .evenO →
      ((L.table G.extension).group q).haar.Regular)
    (_signed : SignedData (L.ops G.extension) P.p) (_inv : MixedLeviInvolutions (L.ops G.extension) P.p)
    {X : StarData.{u,g,max g (u+1) r,i,o}} (E : MixedGamma.Expansion c.X C X)
    (_mixed : SimConj (fun t => (E.A.val t).val) (arthurBlock (c.blocks.weilFamily.rep C.ρ) (C.d - 1).toPNat' 2))
    (_inputs : ∀ good : (L.table G.extension).C.goodType ((L.table G.extension).P c.key).group (c.pres.gl c.T.j),
      let T := (MixedAllMove.ofCatalog lem.move P hr good B flip).some
      let F : StarFieldModels (c.X.D.factors.place c.T.base) (L.table G.extension) := c.inRange.2.1.1.symm ▸ A.M
      (∀ s, ∃ (Y : (L.transfer G.extension).OrderedCuts P.x (T.move s))
        (Z : (L.transfer G.extension).OrderedCuts P.y s),
        MixedAllGeometry.Charts.{t,v,k,i,g,max g (u+1) r,o,a,u,z} A.P.F.Carrier ops.operators.models Y Z) ∧
      Nonempty (DistinctRows.{u,g,max g (u+1) r,i,o,w,t,v,k,a,l,uc,ul,n,m,z} (G := G) lem.keys T U E F))
    {e x y : Key G.extension} {p : (L.table G.extension).Presentation e}
    {O : MixedHead.Rows P.q p x y (MixedShift.replacement c.X C id rfl rfl).blocks I.block}
    {J : JacquetTable (L.table G.extension) W} {N : Module.End ℕ (TableIrr (L.table G.extension) →₀ ℕ)}
    (D : MixedHead.SelectionData.{u,g,max g (u+1) r,i,o,w,t,v,k,a,l,h,b} P O J N)
    (_geometry : (L.table G.extension).C.kind ((L.table G.extension).P P.x).group = .evenO →
      Tempered.InducedLabels.ReflectionChart.{t,v,k,i,g,max g (u+1) r,o,a,f,q} (L.ops G.extension) P.p ∧
      MixedAllReflection.Sign (L.ops G.extension) P.p)
    (_hD : U.J = D.swap.dual) (_temp : e.G.Tempered e.ψ),
    (L.table G.extension).C.goodType ((L.table G.extension).P c.key).group (c.pres.gl c.T.j) →
    MixedAllRows.Source.{u,g,max (u+1) r,i,o,w,t,v,k,a,l,uc,ul,n} P D.swap.dual
      (fun Q => MixedHead.Moves.{u,g,max (u+1) r,i,o,w,t,v,k,a,l} (P := P) Q ∧ ∀ π, HEq (Q.dual π) (D.swap.dual.dual _ π))

#check LocalOrdered
#check DistinctRows
#check Lemmas
#check AllScopeStatement
end Langlands.Endoscopy.CoTempered.MixedAllScope
