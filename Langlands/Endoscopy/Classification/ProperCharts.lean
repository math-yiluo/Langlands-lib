import Langlands.Endoscopy.Classification.ProperRational
import Langlands.Endoscopy.Classification.ResidualPath
import Langlands.Endoscopy.Classification.WordOrdered
import Langlands.Endoscopy.CoTempered.MixedAllReflection

/-! # Constructing proper packets from ordered lifts and a rational position -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet CoTempered CoTempered.PacketCoordinates CoTempered.OrderedSwap Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u t v k i g r o a l f b d z s m
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable.Transfers.Operators
variable {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

/-- Ordered lifts and the geometry for the good reflection kernels. -/
structure ProperChart (R : D.Operators) (p : B.Presentation x) : Prop where
  lifts : ∃ (Λ : Type l) (S : StandardModules.{g,max g r,l} Λ)
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S),
    Nonempty (OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} A R p)
  even : B.C.kind (B.P x).group = .evenO →
    Tempered.InducedLabels.ReflectionChart.{t,v,k,i,g,max g r,o,a,s,m} R p ∧
      MixedAllReflection.Sign R p

theorem ProperChart.ordered (T : R.ProperChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z,s,m} p)
    (reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,g,max g r,o,a,s,m}) :
    R.OrderedChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} p := by
  refine ⟨T.lifts,?_⟩
  intro he hd ecr hf signed τ a
  exact reflection R p τ a he hd ecr hf signed (T.even he).1 (T.even he).2

/-- Data for positive presentations alone. Each proper residual of an even
orthogonal target uses just one descending path. -/
structure ProperCharts (R : D.Operators) (chart : ∀ y, B.Presentation y → Prop) (x : Key K) : Prop where
  position : ∃ p : B.Presentation x, 0 < p.t ∧ (R.model p).RationalPosition
  proper : ∀ p : B.Presentation x, 0 < p.t → (R.model p).Normalized (B.group x) ∧ chart x p
  path : B.C.kind (B.P x).group = .evenO → ∀ p : B.Presentation x, 0 < p.t →
    B.ResidualPath chart p.residual

end PacketTable.Transfers.Operators

namespace LocalSystem
open PacketTable.Transfers.Operators
open private ordered_signed ordered_reflect from Langlands.Endoscopy.Classification.WordOrdered

section
variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} W} {G : Index (Quadratic W)}
    {x : Key K} {chart : ∀ y, (L.table K).Presentation y → Prop}

theorem proper_operators
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,g,r,o,a,l,f,b,d,z})
    (hp : L.PacketInput G) (ep : (L.table K).TrivialEndpoint) (I : Reflections (L.table K))
    (hd : ∀ j, (L.table K).C.dim ((L.table K).C.dualConj j) = (L.table K).C.dim j)
    (lower : ∀ y : Key K, y.G.Smaller G → (L.ops K).ALIR y ∧ (L.ops K).Scalar y ∧
      ((L.table K).packet y).ConstantOnFibers)
    (charts : ∀ y : Key K, y.G.degree ≤ G.degree → ∀ p : (L.table K).Presentation y,
      0 < p.t → chart y p → (L.ops K).OrderedChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} p)
    (le : x.G.degree ≤ G.degree) (T : (L.ops K).ProperCharts chart x)
    (p : (L.table K).Presentation x) (ht : 0 < p.t) :
    (L.ops K).ActionLaws p ∧
    ((L.table K).C.kind ((L.table K).P x).group = .evenO → (L.ops K).SignedPairs p) := by
  have lt : p.residual.G.Smaller G := Nat.lt_of_lt_of_le (p.proper ht).smaller le
  have act : (L.table K).HasDetAction p.residual := by
    intro he
    have path := T.path ((p.proper ht).residual_kind.symm.trans he) p ht
    refine (path.evenAction ep hd lower ?_ lt).hasDetAction he
    intro y hy q hq c
    exact ordered_reflect ordered rules hp ep I hd lower (Nat.le_of_lt hy) hq
      (charts y (Nat.le_of_lt hy) q hq c)
  have ch := charts x le p ht (T.proper p ht).2
  have signed := ordered_signed ordered rules hp ep I le ht ch act
  have product : (L.ops K).ProductTests p := ⟨signed.2,fun c => (signed.1 c).2⟩
  have ecr : (L.transfer K).ECR2 p.residual := by
    generalize p.residual = y at lt ⊢
    obtain ⟨H,rfl,φ⟩ := y
    exact (hp.2 H lt φ).1.2.2
  have hf := (lower _ lt).2.2
  refine ⟨product.laws (fun c => (signed.1 c).1) ecr hf,fun he => ?_⟩
  exact (ch.reflect he hd ecr hf signed).signedPairs ht he (PacketTable.central_det_evenO hd he) act

end

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p}
    {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C D : Comparisons (localWeilGroup F)}
    {H : ((L.table G.extension).P (G.key ψ)).family.Full →
      (L.table G.extension).S.Test ((L.table G.extension).P (G.key ψ)).group → ℂ}

/-- At a key with a proper self-dual presentation the supported comparisons
suffice, without any calculation of the whole-model generators at this key. -/
theorem properPacket_of_charts
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,t,max (t+1) r,o,a,s,m})
    (P : L.PureRange C G) (below : (L.row.componentClaims D).Below G)
    (smaller : ∀ J : Index (Quadratic (localWeilGroup F)), J.Smaller G → ∀ φ, L.WordPacket J φ)
    (I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (strings : L.row.TowerStrings.{t,v,k,i,max (t+1) r,o,a} F G.extension)
    (T : (L.row.ops G.extension).ProperCharts.{t,v,k,i,t,max (t+1) r,o,a} (fun _ q =>
      (L.row.ops G.extension).ProperChart.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} q) (G.key ψ))
    (cmp : (L.row.ops G.extension).ProperComparison.{t,v,k,i,t,max (t+1) r,o,a} (G.key ψ) H) :
    ∃ Q, (L.row.ops G.extension).ProperPacket.{t,v,k,i,t,max (t+1) r,o,a} (G.key ψ) H Q := by
  let B := L.table G.extension
  have hd : ∀ j, B.C.dim (B.C.dualConj j) = B.C.dim j := by
    obtain ⟨_,_,M,_⟩ := strings
    exact fun j => (M.dual G rfl j).dim
  have ops := proper_operators.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z} ordered rules P.packet (P.endpoint _) I hd
    (WordPacket.lowerOperators smaller) (fun _ _ _ _ c => ProperChart.ordered.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} c reflection) le_rfl T
  have forms := L.row.proper_ind_unitary.{t,v,k,i,max (t+1) r,o,a} F below strings ψ
  obtain ⟨q,hq,hpos⟩ := T.position
  obtain ⟨N,M,X,geom⟩ := hpos.contracting
  exact ProperComparison.of_contraction.{t,v,k,i,t,max (t+1) r,o,a} cmp
    (fun q h => (ops q h).1) (fun he q h => (ops q h).2 he)
    (fun q h => forms (q.proper h) _ (T.proper q h).1) hq geom

end LocalSystem
end Langlands.Endoscopy.Classification
