import Langlands.Endoscopy.Classification.ProperAssigned
import Langlands.Endoscopy.Classification.ProperWeilSamples
import Langlands.Endoscopy.Classification.ProperHeadCorner

/-! # Testing the prescribed packet with Weil weights and GL head traces -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Packet.BlockProjection SimultaneousTransfer Langlands.Weil.Local
open Parameter Parameter.LocalKind CoTempered Langlands.Correspondence
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u t v k i r o a l f b d z s m α β γ
local instance assignedTopology {p : ℕ} [Fact p.Prime] (E : PadicField.{t} p) : TopologicalSpace E.Carrier :=
  E.canonicalTopologicalData.topology

namespace LocalSystem
open PacketTable.Transfers.Operators
open CoTempered.PacketCoordinates CoTempered.OrderedSwap

/-- The reference GL heads can be tested separately on their detecting levels.
For the classical group a common set of cosets tests the prescribed packet. -/
def ProperWeilAssignedStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F E : PadicField.{t} p}
    {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C D : Comparisons (localWeilGroup F)}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) ((L.table G.extension).C.dim b)}
    {M : (L.table G.extension).TensorCatalog ρ} {e : ReciprocityCandidate E}
    {c : SupercuspidalMap.{t,0,max (t+1) r} E}
    {ν : localWeilGroup E →* (L.table G.extension).C.U}
    (H : PacketTable.TwistCoordinates.Along.{t,v,k,i,max (t+1) r,o} (F := F) (E := E) M e ν)
    (hc : SupercuspidalDeterminantCompatibility E e c) (_ht : SupercuspidalTwistCompatibility E e c)
    {ι : ∀ n, ((L.row.ops G.extension).linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier}
    (S : (L.row.ops G.extension).linear.HeadSamples.{t,v,k,i,t,max (t+1) r,o} M.weilRow ι hc)
    (_agree : ∀ b, (S.sample b).Agree)
    (_ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (_rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (_reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,t,max (t+1) r,o,a,s,m})
    (_P : L.PureRange C G) (_below : (L.row.componentClaims D).Below G)
    (_smaller : ∀ J : Index (Quadratic (localWeilGroup F)), J.Smaller G → ∀ φ, L.WordPacket J φ)
    (_I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (_T : (L.row.ops G.extension).ProperCharts.{t,v,k,i,t,max (t+1) r,o,a} (fun _ q =>
      (L.row.ops G.extension).ProperChart.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} q) (G.key ψ))
    (_hn : ¬ G.Tempered ψ)
    (_pr : PrincipalReduction.{t,v,k,i,t,max (t+1) r,o,a} (L.row.ops G.extension) (G.key ψ))
    (_pairs : WeilPairs.{t,v,k,i,max (t+1) r,o,a} (L.row.ops G.extension) (G.key ψ) e H.weights ι)
    (_geo : ∀ s, (L.table G.extension).SimpleSides (G.key ψ) s →
      (L.row.transfer G.extension).OverlapGeometry.{t,v,k,i,t,max (t+1) r,o,a,α,β,γ} (G.key ψ) s)
    (_ord : SimultaneousTransfer.ParabolicChart.OrdinaryInductionTraceStatement.{t,max (t+1) r})
    (_ind : SimultaneousTransfer.ParabolicChart.InductionTraceStatement.{t,t,max (t+1) r,max (t+1) r})
    {q : (L.table G.extension).Presentation (G.key ψ)} (_hq : 0 < q.t),
    (L.row.ops G.extension).AssignedCriterion.{t,v,k,i,t,max (t+1) r,o,a} q

end LocalSystem
end Langlands.Endoscopy.Classification
