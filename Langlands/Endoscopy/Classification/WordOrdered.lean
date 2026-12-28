import Langlands.Endoscopy.Classification.WordPartners
import Langlands.Endoscopy.CoTempered.MixedLeviOrdered

/-! # Word comparisons from ordered Levi lifts -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet CoTempered CoTempered.PacketCoordinates CoTempered.OrderedSwap Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
universe u t v k i g r o a l f b d z
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable.Transfers.Operators
open Presentation
variable {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

/-- Ordered lifts and a reflection comparison conditional on the signed Levi
calculation. The latter is needed only for full even orthogonal groups. -/
structure OrderedChart (R : D.Operators) (p : B.Presentation x) : Prop where
  lifts : ∃ (Λ : Type l) (S : StandardModules.{g,max g r,l} Λ)
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S),
    Nonempty (OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p)
  reflect : B.C.kind (B.P x).group = .evenO →
    (∀ j, B.C.dim (B.C.dualConj j) = B.C.dim j) →
    D.ECR2 p.residual → (B.packet p.residual).ConstantOnFibers → SignedData R p → R.ClassReflection p

/-- On the smaller even orthogonal keys only one positive chart is needed
when the generators are not evaluated on the whole model. -/
def OrderedBelow (R : D.Operators) (G : Index (Quadratic W)) : Prop :=
  ∀ y : Key K, y.G.Smaller G → B.C.kind (B.P y).group = .evenO → 0 < y.G.degree →
    SecondCountableTopology (B.group y).X ∧ (R.GeneratorTests (whole B y) ∨
      ∃ p : B.Presentation y, 0 < p.t ∧ R.OrderedChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} p)

structure OrderedTests (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop extends R.WordComparisons x F where
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = F 0 h.val
  empty : R.EmptyGeometry x
  identity : ∀ p : B.Presentation x, p.t = 0 → (∀ c, R.NormalizedUnit p c) ∧ R.ResidualExtension p
  proper : ∀ p : B.Presentation x, 0 < p.t → (R.model p).Normalized (B.group x) ∧
    R.OrderedChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} p
  even : B.C.kind (B.P x).group = .evenO →
    SecondCountableTopology (B.group x).X ∧ R.GeneratorTests (whole B x)

end PacketTable.Transfers.Operators

namespace LocalSystem
open PacketTable.Transfers.Operators
section Ordered
variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} W} {G : Index (Quadratic W)}
    {x : Key K} {p : (L.table K).Presentation x}
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,g,r,o,a,l,f,b,d,z})
    (hp : L.PacketInput G) (ep : (L.table K).TrivialEndpoint) (I : Reflections (L.table K))
    (hd : ∀ j, (L.table K).C.dim ((L.table K).C.dualConj j) = (L.table K).C.dim j)
    (lower : ∀ y : Key K, y.G.Smaller G → (L.ops K).ALIR y ∧ (L.ops K).Scalar y ∧
      ((L.table K).packet y).ConstantOnFibers)
    (tests : (L.ops K).OrderedBelow.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} G)
include ordered rules hp ep I

private theorem ordered_signed (le : x.G.degree ≤ G.degree) (ht : 0 < p.t)
    (T : (L.ops K).OrderedChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} p)
    (act : (L.table K).HasDetAction p.residual) : SignedData (L.ops K) p := by
  obtain ⟨Λ,S,A,⟨U⟩⟩ := T.lifts
  exact ordered rules L G hp le A p (lt_of_lt_of_le (p.proper ht).smaller le) ep I
    (fun he => act he.1) U

include hd lower

private theorem ordered_reflect (le : x.G.degree ≤ G.degree) (ht : 0 < p.t)
    (T : (L.ops K).OrderedChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} p)
    (he : (L.table K).C.kind ((L.table K).P x).group = .evenO) : (L.ops K).ClassReflection p := by
  have lt : p.residual.G.Smaller G := Nat.lt_of_lt_of_le (p.proper ht).smaller le
  have ecr : (L.transfer K).ECR2 p.residual := by
    generalize p.residual = y at lt ⊢
    obtain ⟨H,rfl,φ⟩ := y
    exact (hp.2 H lt φ).1.2.2
  intro τ a
  have act : (L.table K).HasDetAction p.residual := fun _ => ⟨τ,⟨a⟩⟩
  exact T.reflect he hd ecr (lower _ lt).2.2 (ordered_signed ordered rules hp ep I le ht T act) τ a

include tests

theorem ordered_actions (y : Key K) (lt : y.G.Smaller G) : (L.table K).EvenAction y := by
  refine evenAction_below ep hd lower ?_ y lt
  intro z hz he pos
  obtain ⟨sc,branch⟩ := tests z hz he pos
  refine ⟨inferInstance,?_⟩
  rcases branch with direct | ⟨q,hq,T⟩
  · exact .inl direct
  exact .inr ⟨q,hq,ordered_reflect ordered rules hp ep I hd lower (Nat.le_of_lt hz) hq T he⟩

theorem ordered_reflectionTests (le : x.G.degree ≤ G.degree)
    {F : A ((L.table K).P x).I → (L.table K).S.Test ((L.table K).P x).group → ℂ}
    (T : (L.ops K).OrderedTests.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} x F) :
    (L.ops K).ReflectionTests x F := by
  have act (q : (L.table K).Presentation x) (ht : 0 < q.t) :=
    (ordered_actions ordered rules hp ep I hd lower tests q.residual
      (Nat.lt_of_lt_of_le (q.proper ht).smaller le)).hasDetAction
  have signed (q : (L.table K).Presentation x) (ht : 0 < q.t) :=
    ordered_signed ordered rules hp ep I le ht (T.proper q ht).2 (act q ht)
  refine ⟨T.toWordComparisons,T.principal,T.empty,?_,fun q hq => (T.identity q hq).2,?_,
    fun he => (T.even he).1,fun he => (T.even he).2,?_⟩
  · intro q c
    rcases Nat.eq_zero_or_pos q.t with ht | ht
    · exact (T.identity q ht).1 c
    exact ((signed q ht).1 c).1
  · intro q ht
    exact ⟨(T.proper q ht).1,(signed q ht).2,fun c => ((signed q ht).1 c).2⟩
  · intro he q ht
    have cmp := ordered_reflect ordered rules hp ep I hd lower le ht (T.proper q ht).2 he
    exact cmp.signedPairs ht he (PacketTable.central_det_evenO hd he) (act q ht)

end Ordered

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p}
    {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C : Comparisons (localWeilGroup F)}

theorem WordPacket.lowerOperators
    (smaller : ∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G → ∀ φ, L.WordPacket H φ)
    {K : Option (Quadratic (localWeilGroup F))} (y : Key K) (hy : y.G.Smaller G) :
    (L.row.ops K).ALIR y ∧ (L.row.ops K).Scalar y ∧
      ((L.row.table K).packet y).ConstantOnFibers := by
  obtain ⟨J,rfl,φ⟩ := y
  have h := smaller J hy φ
  exact ⟨h.relations.2,h.scalar,h.constant⟩

theorem wordAt_of_ordered
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (P : L.PureRange C G) (ht : ¬ G.Tempered ψ)
    (smaller : ∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G → ∀ φ, L.WordPacket H φ)
    (I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (strings : L.row.TowerStrings.{t,v,k,i,max (t+1) r,o,a} F G.extension)
    (below : (L.row.ops G.extension).OrderedBelow.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z} G)
    (tests : ∃ H, (L.row.ops G.extension).OrderedTests.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z}
      (G.key ψ) H) : L.WordAt F G ψ := by
  obtain ⟨H,T⟩ := tests
  refine wordAt_of_reflections ht smaller strings ⟨H,?_⟩
  refine ordered_reflectionTests ordered rules P.packet (P.endpoint _) I ?_ ?_ below le_rfl T
  · obtain ⟨_,_,M,_⟩ := strings
    exact fun j => (M.dual G rfl j).dim
  · exact WordPacket.lowerOperators smaller

end LocalSystem
end Langlands.Endoscopy.Classification
