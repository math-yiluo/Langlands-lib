import Langlands.Endoscopy.CoTempered.MixedHeadDual
import Langlands.Endoscopy.CoTempered.MixedHeadFamily
import Langlands.Endoscopy.CoTempered.MixedComponentTableAssembly
import Langlands.Endoscopy.CoTempered.MixedComparisonPair

/-! # The duality in the mixed induction and Jacquet tables -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedComparisonKeys
open scoped Classical
universe u g r i o w t v k a l h f s m
set_option maxHeartbeats 3600000
namespace MixedHead
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl)}
    {e x z : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    (D : SelectionData.{u,g,r,i,o,w,t,v,k,a,l,h,m} P U T I)

local notation "B₀" => L.table K

/-- Compare the actual images on one splitting at the dual key. The target
of each summand is prescribed by the duality of the Jacquet diagram. -/
def SelectionData.Images (H : P.q.Counts) : Prop :=
  ∃ S : (L.ops K).Splitting P.q H, ∀ (b : P.q.Class) (c : P.p.Class), D.dual.dual b.val = c.val →
    Nonempty (DualImages (S b) ((L.ops K).ind P.p c)
      (fun j => ((B₀).group P.x).model
        (Equiv.cast (congrArg (B₀).S.Irr ((B₀).unique (((B₀).group_eq P.y).trans
          (P.group.trans ((B₀).group_eq P.x).symm)))) (D.swap.dual.dual _ (H.label b.val j)))
        |>.representation))

/-- A comparison for both possible inner inductions. Its ambient inverse
is valid for every subsequent transport realizing this same duality. -/
structure Linked (N : P.p.Counts) (H : P.q.Counts) where
  J : MixedAubert.Comparison P.p N P.q H
  residual : ∀ v, D.dual.dual (J.residual v) = v
  ambient : ∀ Q : MixedPairing.Comparison (L.transfer K) P.y P.x,
    (∀ v, HEq (Q.dual v) (D.swap.dual.dual _ v)) → ∀ v, Q.dual (J.ambient v) = v
  base : ∀ v, D.run.U ⟨((B₀).P P.p.residual).group,v⟩ = ⟨((B₀).P P.q.residual).group,J.residual v⟩
  ext : ∀ v, D.run.U ⟨((B₀).P P.x).group,v⟩ = ⟨((B₀).P P.y).group,J.ambient v⟩
end MixedHead
open MixedHead

/-- The mixed comparison uses the same table permutation on both fibers,
including when the ambient component comparison is chosen afterwards. -/
def MixedHeadAlignedStatement : Prop :=
  MixedHeadDualStatement.{t,v,k,i,g,r,o,a} → DualSplittingStatement.{g,max g r,r,o,t,v,k,i,o,a,0} →
  MixedPairingStatement.{t,v,k,i,g,r,o,a} → LocalIndependenceStatement.{t,v,k,i,g,r,o} →
  MixedComponentTableAssemblyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,s} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl)}
    {e x z : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    (D : SelectionData.{u,g,r,i,o,w,t,v,k,a,l,h,m} P U T I) {N : P.p.Counts} {H : P.q.Counts},
    L.PacketInput c.key.G → (L.ops K).Realizes P.p N → D.Images H → Nonempty (Linked D N H)

#check MixedHeadAlignedStatement
end Langlands.Endoscopy.CoTempered
