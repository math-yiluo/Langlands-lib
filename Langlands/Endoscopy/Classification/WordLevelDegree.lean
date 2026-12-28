import Langlands.Endoscopy.Classification.WordLevels
import Langlands.Endoscopy.CoTempered.MixedAllReflection

/-! # Reflection geometry and a single pair in degree induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet CoTempered CoTempered.OrderedSwap Langlands.Weil.Local SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u t v k i g r o a l f b d z m n s

namespace PacketTable.Transfers.Operators
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

/-- Ordered lifts for the Levi calculation, with reflection geometry only for
full even orthogonal targets. -/
structure LevelChart (R : D.Operators) (x : Key K) (p : B.Presentation x) : Prop where
  lifts : ∃ (Λ : Type l) (S : StandardModules.{g,max g r,l} Λ)
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S),
    Nonempty (OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p)
  geometry : B.C.kind (B.P x).group = .evenO →
    Tempered.InducedLabels.ReflectionChart.{t,v,k,i,g,max g r,o,a,m,n} R p ∧
      MixedAllReflection.Sign R p

theorem LevelChart.ordered
    (comparison : MixedAllReflection.AllReflectionStatement.{t,v,k,i,g,max g r,o,a,m,n})
    (c : R.LevelChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z,m,n} x p) :
    R.OrderedChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} p := by
  refine ⟨c.lifts,?_⟩
  intro he hd ecr hc signed τ act
  exact comparison R p τ act he hd ecr hc signed (c.geometry he).1 (c.geometry he).2

end PacketTable.Transfers.Operators

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p}
    {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {C : Comparisons (localWeilGroup F)}

/-- The mixed comparison precedes the parabolic choice. Once all current
word packets are available, one suitable pair suffices at each remaining key. -/
theorem WordDegree.of_levels
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (comparison : MixedAllReflection.AllReflectionStatement.{t,v,k,i,t,max (t+1) r,o,a,m,n})
    (I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (cat : L.row.InductionCatalog.{t,v,k,i,max (t+1) r,o,a} F G.extension)
    (mixed : L.PureRange C G → (∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G →
      ∀ φ, L.WordPacket H φ) → ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ →
        ((L.table G.extension).DistinctGood (G.key ψ) ∧ L.WholeTests G ψ) ∨
        ∃ H, (L.row.ops G.extension).LevelTests.{t,v,k,i,t,max (t+1) r,o,a}
          ((L.row.ops G.extension).LevelChart.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,m,n}) (G.key ψ) H)
    (marked : L.PureRange C G → (∀ ψ, L.WordPacket G ψ) → ∀ ψ, G.CoTempered ψ →
      ¬ G.Tempered ψ → (L.table G.extension).RepeatedSelfDual (G.key ψ) →
      ∃ q : (L.table G.extension).Presentation (G.key ψ), q.t = 1 ∧
        (L.row.ops G.extension).MarkedCoordinates.{t,v,k,i,t,max (t+1) r,o,a} q)
    (other : L.PureRange C G → (∀ ψ, L.WordPacket G ψ) → ∀ ψ, ¬ G.Tempered ψ →
      ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      ¬ (L.table G.extension).RepeatedSelfDual (G.key ψ) →
      ∃ q : (L.table G.extension).ProperInduction (G.key ψ), q.UnmarkedPair ∧
        ParabolicChart.OrdinaryInductionTraceStatement.{t,max (t+1) r} ∧
          (L.row.ops G.extension).CosetModel.{t,v,k,i,t,max (t+1) r,o,a,s} q) :
    L.WordDegree.{t,v,k,i,r,o,a,s} F C G := by
  obtain ⟨strings,_,remove⟩ := InductionCatalog.consequences F L.row cat
  constructor
  · intro pure smaller ψ ht hc
    rcases mixed pure smaller ψ ht hc with h | tests
    · exact .inl h
    exact wordAt_of_levels ordered rules pure ht smaller I strings
      (fun _ _ _ _ c => c.ordered comparison) tests
  intro pure packet ψ
  apply ParabolicAt.of_single
  intro ht hd hu
  refine ⟨strings,?_⟩
  by_cases hn : (L.table G.extension).RepeatedSelfDual (G.key ψ)
  · obtain ⟨⟨A⟩,_,_,_,M,_⟩ := cat
    have pos := ((remove (G.key ψ)).repeated_iff (L.presents _ _) ht
      (M.dual_involutive A).injective).mp hn
    obtain ⟨q,hq,coords⟩ := marked pure packet ψ (hu.resolve_right (fun h => h pos)) ht hn
    exact .inl ⟨q,hq,coords.normalized⟩
  obtain ⟨q,hq,ord,model⟩ := other pure packet ψ ht hd hn
  exact .inr ⟨q,hq,.inr ⟨ord,model.spanning hq⟩⟩

end LocalSystem
end Langlands.Endoscopy.Classification
