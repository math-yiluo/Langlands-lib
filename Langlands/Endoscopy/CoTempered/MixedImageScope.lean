import Langlands.Endoscopy.CoTempered.MixedImageFamily
import Langlands.Endoscopy.CoTempered.MixedPowerModels

/-! # Enlarged comparison in the common field with projected matching -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable MixedAmbientFamily MixedComparisonKeys MixedKeyRows MixedAllSource
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped Classical
open MixedEndpoint MixedPlane MixedTableScope MixedComponentSelectionTable PacketCoordinates
open scoped PadicField.CanonicalLocalField
universe u g r i o w t v k a l uc ul n j z h b f q f₀ b₀ d₀ z₀
set_option maxHeartbeats 8500000

namespace MixedImageScope

/-- The same comparison works for all realizations of the auxiliary expansion. -/
def Source {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c} (P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl))
    (J : (L.table K).Duality) : Prop :=
  ∃ Q : MixedPairing.Comparison (L.transfer K) P.y P.x,
    MixedHead.Moves (P := P) Q ∧ (∀ π, HEq (Q.dual π) (J.dual _ π)) ∧ Q.sign = J.sign _ ∧
    ∀ {X : StarData.{u,g,max g r,i,o}} (E : MixedGamma.Expansion c.X C X),
      Nonempty (MixedBranch.Factors.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
        (p := P.p) (hρ := rfl) (hg := rfl) (dual := id) E Q)

/-- General implications for the smaller Levi, the ambient comparison and its ordered factors. -/
structure Lemmas : Prop where
  ordered : MixedLeviOrderedStatement.{u,t,v,k,i,u,max (u+1) r,o,a,l,f₀,b₀,d₀,z₀}
  lifts : MixedLeviOrdered.Lemmas.{u,t,v,k,i,u,max (u+1) r,o,a,l,f₀,b₀,d₀,z₀}
  family : MixedImageFamilyStatement.{u,r,i,o,w,t,v,k,a,l,uc,ul,n,j}
  image : MixedImageFamily.Lemmas.{u,r,i,o,w,t,v,k,a,l,uc,ul,n,j}
  operators : MixedAllOperators.AllOperatorsStatement.{t,v,k,i,u,r,o,u}
  keys : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u}
  move : MixedAllMove.AllMoveStatement.{u,u,max (u+1) r,i,o,w,t,v,k,a,l}
  align : MixedAllAlign.AllAlignStatement.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,u}
  range : MixedAllRange.AllRangeStatement.{u,u,max (u+1) r,i,o,w,t,v,k,a,l}
  fibers : MixedLeviFibersStatement.{t,v,k,i,u,max (u+1) r,o,a}
  geometryLemmas : MixedAllGeometry.Lemmas.{t,v,k,i,u,max (u+1) r,o,a,u,z}
  geometry : MixedAllGeometry.AllGeometryStatement.{t,v,k,i,u,max (u+1) r,o,a,u,z}
  determinant : MixedAllDeterminant.AllDeterminantStatement.{t,v,k,i,u,max (u+1) r,o,a}
  reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,u,max (u+1) r,o,a,f,q}

end MixedImageScope

/-- The identity parabolic comparison and ordered lifts supply normalization in
both types. In good type also compare the enlarged pair on the invariant image. -/
def MixedImageScopeStatement : Prop :=
  ∀ (lem : MixedImageScope.Lemmas.{u,r,i,o,w,t,v,k,a,l,uc,ul,n,j,z,f,q,f₀,b₀,d₀,z₀})
    {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,u,max (u+1) r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{u,max (u+1) r,l} Λ} {W : Type w} [DecidableEq W]
    (A : StarCommonField.{u,u,max (u+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    (B : (L.table G.extension).TensorCatalog A.M.rep)
    {c : StarPacketCase.{u,u,max (u+1) r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope.{u,u,max (u+1) r,i,o,t,v,k,a,l} L G (A.domain (L.ops G.extension)))} {C : StarChain c.X.φ₀ c.X.p₀}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C id rfl rfl)}
    {U : (L.table G.extension).AubertFamily.{t,v,k,i,u,max (u+1) r,o,n} G.degree}
    (_hc : C.CaseC)
    (_comp : MixedAllWeights.Comparison A.M U.R)
    (_shape : ∃ line : W → B.T, ∀ z, B.shape (I.block z) = (line z.1,z.2))
    (flip : I.flip = B.exchange)
    (_hp : L.PacketInput G) (hr : StandardRange (L.table G.extension)) (_coords : PacketCoordinates (L.table G.extension))
    (_choices : (L.transfer G.extension).WeilChoices A.M.rep P.x.G)
    (_assigned : U.Assigned) (_star : U.Star)
    (ops : (L.table G.extension).GeometricOperators.{t,v,k,i,u,r,o,u} A.P.F.Carrier)
    (_hj : U.J = (L.table G.extension).duality ops.operators.models)
    (_point : ∀ H, (L.table G.extension).C.kind H ≠ .evenO →
      ((L.table G.extension).index H).degree = 0 → Subsingleton ((L.table G.extension).Y.group H).X)
    (_regular : ∀ q : Key G.extension, q.G.degree ≤ G.degree → q.G.Tempered q.ψ →
      (L.table G.extension).C.kind ((L.table G.extension).P q).group = .evenO →
      ((L.table G.extension).group q).haar.Regular)
    (_endpoint : (L.table G.extension).TrivialEndpoint)
    (_reflections : OrderedSwap.Reflections.{t,v,k,i,u,max (u+1) r,o} (L.table G.extension))
    (_levi : MixedPowerRow.Operators.{u,u,max (u+1) r,i,o,t,v,k,a,l,f₀,b₀,d₀,z₀} (L := L) A P.p)
    (_inputs : letI : CharZero A.P.F.Carrier := Algebra.charZero_of_charZero (Padic A.P.p) A.P.F.Carrier
      ∀ good : (L.table G.extension).C.goodType ((L.table G.extension).P c.key).group (c.pres.gl c.T.j),
      let T := (MixedAllMove.ofCatalog lem.move P hr good B flip).some
      let F : StarFieldModels (c.X.D.factors.place c.T.base) (L.table G.extension) := c.inRange.2.1.1.symm ▸ A.M
      (∀ s, ∃ (Y : (L.transfer G.extension).OrderedCuts P.x (T.move s))
        (Z : (L.transfer G.extension).OrderedCuts P.y s),
        MixedAllGeometry.Charts.{t,v,k,i,u,max (u+1) r,o,a,u,z} A.P.F.Carrier ops.operators.models Y Z) ∧
      ∃ (X : StarData.{u,u,max (u+1) r,i,o}) (E : MixedGamma.Expansion c.X C X),
        SimConj (fun t => (E.A.val t).val) (arthurBlock (c.blocks.weilFamily.rep C.ρ) (C.d - 1).toPNat' 2) ∧
        Nonempty (MixedImageFamily.DistinctRows.{u,r,i,o,w,t,v,k,a,l,uc,ul,j} lem.keys T E F ops))
    (_geometry : (L.table G.extension).C.kind ((L.table G.extension).P P.x).group = .evenO →
      Tempered.InducedLabels.ReflectionChart.{t,v,k,i,u,max (u+1) r,o,a,f,q} (L.ops G.extension) P.p ∧
      MixedAllReflection.Sign (L.ops G.extension) P.p),
    Normalized (L.ops G.extension) P.p ∧
    ∀ {e x y : Key G.extension} {p : (L.table G.extension).Presentation e}
    {O : MixedHead.Rows P.q p x y (MixedShift.replacement c.X C id rfl rfl).blocks I.block}
    {J : JacquetTable (L.table G.extension) W} {N : Module.End ℕ (TableIrr (L.table G.extension) →₀ ℕ)}
    (D : MixedHead.SelectionData.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,h,b} P O J N),
    U.J = D.swap.dual → e.G.Tempered e.ψ →
    (L.table G.extension).C.goodType ((L.table G.extension).P c.key).group (c.pres.gl c.T.j) →
    MixedImageScope.Source.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,uc,ul} P D.swap.dual

#check MixedImageScope.Source
#check MixedImageScopeStatement
end Langlands.Endoscopy.CoTempered
