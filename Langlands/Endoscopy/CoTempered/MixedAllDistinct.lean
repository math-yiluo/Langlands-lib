import Langlands.Endoscopy.CoTempered.MixedAllCharts
import Langlands.Endoscopy.Classification.SwapCatalog

/-! # Distinct principal charts for the mixed comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllDistinct
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open MixedAmbientFamily MixedAllSource PacketTable MixedComparisonKeys MixedKeyRows
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l uc ul m z d
set_option maxHeartbeats 3600000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

/-- Compare the kind and the actual twisted block multiset of the source factors. -/
def Same (B : PacketTable.{t,v,k,i,g,r,o} K) (x y : Key K) : Prop :=
  x.G.kind = y.G.kind ∧ (B.P x).blocks = (B.P y).blocks

section
variable {L : LocalSystem.{t,v,k,i,g,r,o,a} V}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    (T : MixedAllMove.Data P)
local notation "D₀" => L.transfer K
local notation "s₁" => T.move.symm (P.p.component P.p.flipAll)

/-- The positive comparisons together with the negative ones whose targets
are outside the co-tempered family, at unmarked labels and positive degree. -/
def Used (x y : Key K) : Prop :=
  x.G.degree ≠ 0 ∧ ∃ s, s ≠ 0 ∧ s ≠ s₁ ∧
    ((x = ((D₀).choice P.y s).pos.key ∧ y = ((D₀).choice P.x (T.move s)).pos.key) ∨
     (x = ((D₀).choice P.y s).neg.key ∧ y = ((D₀).choice P.x (T.move s)).neg.key ∧
      ¬ y.G.CoTempered y.ψ))

/-- Omit every occurrence of either marked positive source. -/
def Other (x y : Key K) : Prop :=
  Used T x y ∧ ¬ Same (L.table K) x ((D₀).choice P.y 0).pos.key ∧
    ¬ Same (L.table K) x ((D₀).choice P.y s₁).pos.key
end

/-- Aligned comparisons are unique given the source kind and twisted blocks.
The two hatted charts suffice at all repetitions of their sources. -/
def AllDistinctStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    (T : MixedAllMove.Data P) {F : Type d} [Group F] [TopologicalSpace F]
    {ρ : ∀ b, ARep nonarchimedean F ((L.table K).C.dim b)},
    (L.table K).TensorCatalog ρ → MixedAllAlign.Aligned T G →
    (∀ x y z w, Used T x y → Used T z w → Same (L.table K) x z → x = z ∧ y = w) ∧
    ∀ (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
      (R : MixedOperators.RowContext.{u,uc,ul} c.X.D.factors.F c.X.D.factors.E)
      (J : (L.table K).Duality) {n : ℕ}
      {A : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n}
      (Y : MixedSplit.Family c.X.D.factors.lift A (swapRep c.X.D.factors.gl)),
    let D := L.transfer K
    let s₁ := T.move.symm (P.p.component P.p.flipAll)
    let a₀ := (D.choice P.y 0).pos.key
    let b₀ := (D.choice P.x (T.move 0)).pos.key
    let a₁ := (D.choice P.y s₁).pos.key
    let b₁ := (D.choice P.x (T.move s₁)).pos.key
    R.lift = c.X.D.factors.lift → HattedDegreesStatement.{u,g,r,i,o,w,t,v,k,a,l} →
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y → Nonempty (MixedOperators.Shape (Y.X Y.k.castSucc)) →
    ToGL D a₀ → ToGL D a₁ →
    MixedAllCharts.Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J Y.X a₀ b₀ →
    MixedAllCharts.Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J (fun j : Fin Y.m => Y.X j.castSucc) a₁ b₁ →
    (∀ x y, Other T x y → MixedAllCharts.Side.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J x y) →
    ∀ x y, Used T x y → MixedAllCharts.Side.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J x y

#check AllDistinctStatement
end Langlands.Endoscopy.CoTempered.MixedAllDistinct
