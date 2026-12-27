import Langlands.Endoscopy.CoTempered.MixedAllCatalog
import Langlands.Endoscopy.CoTempered.StarWeilShape
import Langlands.Endoscopy.Classification.SwapCatalog

/-! # Field models for the ordered mixed comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllField
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable MixedAmbientFamily MixedComparisonKeys MixedKeyRows MixedAllSource
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped Classical
universe u g r i o w t v k a l uc ul n m z
set_option maxHeartbeats 4200000

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {H : StarPlace.{u,t} V} (M : StarFieldModels H B)

/-- The ordinary catalog uses the ground field. For a quadratic extension the
catalog realizes the same classes as the field models for the specified lift. -/
def Realization : Prop :=
  match K, B, M with
  | none, B, _ => H.lift = none ∧ Nonempty B.OrdinaryCatalog
  | some _, B, M => ∃ (s : QuadraticWeilLift H.F H.E) (R : ECR.WeilCatalog B.C s),
      H.lift = some s ∧ ∀ b, aClassOf (M.rep b) = R.realize b

/-- Matching towards GL and the charted list for one source key. -/
def Ordered (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    (R : MixedOperators.RowContext.{u,uc,ul} H.F H.E)
    (D : B.Transfers.{t,v,k,i,g,r,o,a}) (J : B.Duality) (x y : Key K) : Prop :=
  ToGL D x ∧ ∃ (n : ℕ) (e : Fin n → B.C.Block), Finset.univ.val.map e = (B.P x).blocks ∧
    MixedAllCharts.Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J (fun j => M.rep (e j)) x y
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
    (M : StarFieldModels (c.X.D.factors.place c.T.base) (L.table K)) (R : c.blocks.WeilFamily)
local notation "D₀" => L.transfer K
local notation "s₁" => T.move.symm (P.p.component P.p.flipAll)

/-- The correspondence, field identifications, expansion and charts.
The unmarked charts use the actual lists in the catalog. -/
structure Data where
  ctx : MixedOperators.RowContext.{u,uc,ul} c.X.D.factors.F c.X.D.factors.E
  lift : ctx.lift = c.X.D.factors.lift
  classes : U.R.Class ≃ IrreducibleBasis.{u,0} (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
  classes_dual : ∀ cl, (match c.X.D.factors.lift with
    | none => dualBasisEquiv (classes cl)
    | some q => q.conjugateDual (classes cl)) = classes (U.R.dual cl)
  weights : (U.R.classes (c.pres.gl c.T.j)).map classes =
    infinitesimalClasses (aClassOf (M.rep (c.pres.gl c.T.j)))
  mixed : SimConj (fun t => (E.A.val t).val) (arthurBlock (R.rep C.ρ) (C.d - 1).toPNat' 2)
  rows : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
    MixedAllCharts.Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J Y.X
      ((D₀).choice P.y 0).pos.key ((D₀).choice P.x (T.move 0)).pos.key ∧
    MixedAllCharts.Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J
      (fun j : Fin Y.m => Y.X j.castSucc) ((D₀).choice P.y s₁).pos.key ((D₀).choice P.x (T.move s₁)).pos.key
  matching : ∀ s, s = 0 ∨ s = s₁ →
    ToGL D₀ ((D₀).choice P.y s).pos.key ∧ FromGL D₀ ((D₀).choice P.x (T.move s)).pos.key
  zero : AtZero U.J
  pos : ∀ s, s ≠ 0 → s ≠ s₁ → ((D₀).choice P.y s).pos.key.G.degree ≠ 0 →
    Ordered.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} M hK ctx D₀ U.J
      ((D₀).choice P.y s).pos.key ((D₀).choice P.x (T.move s)).pos.key
  neg : ∀ s, s ≠ 0 → s ≠ s₁ → ((D₀).choice P.y s).neg.key.G.degree ≠ 0 →
    let z := ((D₀).choice P.x (T.move s)).neg.key
    ¬ z.G.CoTempered z.ψ →
    Ordered.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} M hK ctx D₀ U.J ((D₀).choice P.y s).neg.key z

end

/-- Recover the common twists for alignment and the charted comparison
inputs from the field realizations of the original and twisted blocks. -/
def AllFieldStatement : Prop :=
  CompleteReducibilityStatement.{u} →
  MixedAllCatalog.AllCatalogStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,m,z} →
  ∀ (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m}),
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    (T : MixedAllMove.Data P) (M : StarFieldModels (c.X.D.factors.place c.T.base) (L.table K)),
    Realization M → (L.table K).CommonTwist M.rep ∧
    ∀ (U : (L.table K).AubertFamily.{t,v,k,i,g,r,o,n} G.degree)
      (A : (L.table K).TensorCatalog M.rep) (line : W → A.T),
      (∀ z, A.shape (I.block z) = (line z.1, z.2)) →
      (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
      MixedAllAlign.Aligned T G →
      ∀ {X : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion c.X C X) (R : c.blocks.WeilFamily),
      Data.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,m,z} (G := G) hK T U E M R →
      Nonempty (MixedAllCharts.Data.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,m,z} (G := G) hK T U E)

end Langlands.Endoscopy.CoTempered.MixedAllField
