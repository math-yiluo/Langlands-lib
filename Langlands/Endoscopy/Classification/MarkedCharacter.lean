import Langlands.Endoscopy.Classification.GeneratorPairs

/-! # Character relations for the packet obtained from one positive induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer CoTempered CoTempered.OrderedResidual
open Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a l b c d

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- A common marking with principal character identity and ordered comparisons
on generators. Only the last field uses principal identities through the current degree. -/
structure MarkedIdentities (U : R.MarkedModel p) : Prop where
  common : CommonMarking U
  principal : ECR.ECR1Statement U.packet (D.L x)
  tests : (∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
    R.OverlapComparisons.{u,v,w,i,g,r,o,a,b,c,d} x (R.markedValue p)

namespace MarkedIdentities
variable {U : R.MarkedModel p} (H : MarkedIdentities.{u,v,w,i,g,r,o,a,b,c,d} U)
include H

theorem ordered (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) :
    D.OrderedCharacter x U.packet :=
  ((H.tests first).generators (Q := U.packet) U.distribution).ordered first

theorem route (ha : U.Assigned) :
    R.TraceRoute.{u,v,w,i,g,r,o,a,b,c,d} x (R.markedValue p) := by
  refine ⟨.inr ⟨p,H.common.positive,U.M,U.marking,ha,U.models.markedValue⟩,?_,H.tests⟩
  intro f t hm
  exact (H.principal f t hm).trans (U.distribution 0 t.val)

end MarkedIdentities

section
variable (ht : 0 < p.t) [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper ht).gl j))).X]
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]
    (C : (p.proper ht).MatrixChart.{u,v,w,i,g,r,o,l} R.linear (R.model p))

/-- Data for comparing ordered tests at one presentation, independent of
comparisons between presentations. -/
structure PairGeometry : Prop where
  charts : ∀ s, ∃ (Y : D.OrderedCuts x s) (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x s),
    Geometry Y ∧ Y.KernelRows ∧ A.Generated
  contract : ∀ t, Nonempty (C.PrincipalDescent D t)
  exchange : ∀ s, ¬ p.OrientedPair s → D.Exchanges x s (s + z _)

theorem PairGeometry.inputs (T : PairGeometry.{u,v,w,i,g,r,o,a,l,b,c,d} ht C)
    {U : R.MarkedModel p} (H : CommonMarking U) : PairInputs.{u,v,w,i,g,r,o,a,l,b,c,d} ht C := by
  refine ⟨T.charts,T.contract,T.exchange,?_⟩
  intro q _ hq w f s _
  exact (H.word q hq w f).trans (U.distribution s f)

variable [SecondCountableTopology (B.group (p.proper ht).residual).X]
    [∀ z, Small.{a} (D.L z).Coset]

theorem MarkedModel.identities (U : R.MarkedModel p) (H : CommonMarking U)
    (one : p.t = 1) (ops : R.InductionOperators x) (reflections : R.ReflectionComparison p)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (hy : D.ECR1 p.residual ∧ D.ECR2 p.residual)
    (pc : C.PrincipalContraction D)
    (later : (∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
      PairGeometry.{u,v,w,i,g,r,o,a,l,b,c,d} ht C) :
    MarkedIdentities.{u,v,w,i,g,r,o,a,b,c,d} U := by
  refine ⟨H,U.principal ht C ord ind pc hy.1,?_⟩
  intro first
  have h := PairGeometry.inputs ht C (later first) H
  exact (PairInputs.comparisons ht C h one U reflections ord ind hd hy.2 first).overlap ht ops
    (H.descent p ht)

end

/-- Matrix and transfer data at a presentation. There is no assignment
of the packet at the top in this input. -/
def MarkedChart (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∃ (ht : 0 < p.t) (_ : NonarchimedeanGroup (B.group x).X)
    (_ : SecondCountableTopology (B.group x).X)
    (_ : ∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper ht).gl j))).X)
    (_ : SecondCountableTopology (B.group (p.proper ht).residual).X)
    (_ : ∀ z, SecondCountableTopology (D.gl z).glGroup.X) (_ : ∀ z, Small.{a} (D.L z).Coset)
    (M : (p.proper ht).MatrixChart.{u,v,w,i,g,r,o,l} R.linear (R.model p)),
    Nonempty (M.PrincipalContraction D) ∧
    ((∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
      PairGeometry.{u,v,w,i,g,r,o,a,l,b,c,d} ht M)

def HasMarkedPacket (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∃ U : R.MarkedModel p, U.marking.Restricts ∧ MarkedIdentities.{u,v,w,i,g,r,o,a,b,c,d} U

theorem MarkedChart.construct (T : R.MarkedChart.{u,v,w,i,g,r,o,a,l,b,c,d} p)
    (one : p.t = 1) (ops : R.InductionOperators x) (h : R.ReflectionScalars p)
    (reflection : R.ReflectionComparison p)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (hy : D.ECR1 p.residual ∧ D.ECR2 p.residual)
    (hu : ∀ c : p.Class, IsUnitarizable (R.ind p c))
    (common : ∀ U : R.MarkedModel p, CommonMarking U) :
    R.HasMarkedPacket.{u,v,w,i,g,r,o,a,b,c,d} p := by
  obtain ⟨ht,hn,hx,hg,hr,hz,hs,M,⟨pc⟩,later⟩ := T
  let U := MarkedModel.of_matrix ht M ord hu (h.descent one (ops.laws p))
  exact ⟨U,U.marking.restricts,MarkedModel.identities ht M U (common U) one ops reflection ord ind
    hd hy pc later⟩

end PacketTable.Transfers.Operators

namespace LocalSystem
open PacketTable.Transfers.Operators
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}
    {ψ : G.Param}

theorem marked_packet (below : (L.componentClaims C).Below G)
    (cat : L.InductionCatalog F G.extension) (nt : ¬ G.Tempered ψ)
    (ops : (L.ops G.extension).InductionOperators (G.key ψ))
    (A : (L.ops G.extension).ReductionOperators.{u,v,w,i,u,r,o,a} (G.key ψ))
    {q : (L.table G.extension).Presentation (G.key ψ)} (one : q.t = 1)
    (h : (L.ops G.extension).ReflectionScalars q) (reflection : (L.ops G.extension).ReflectionComparison q)
    (chart : (L.ops G.extension).MarkedChart.{u,v,w,i,u,r,o,a,l,b,c,d} q)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u r})
    (ind : ParabolicChart.InductionTraceStatement.{u,u,max u r,max u r}) :
    (L.ops G.extension).HasMarkedPacket.{u,v,w,i,u,r,o,a,b,c,d} q := by
  have low {K : Option (Quadratic (localWeilGroup F))} (y : Key K) (hy : y.G.Smaller G) :
      (L.transfer K).ECR1 y ∧ (L.transfer K).ECR2 y := by
    obtain ⟨J,rfl,φ⟩ := y
    obtain ⟨_,_,_,_,_,_,_,allJ,_⟩ := below J hy
    exact (allJ φ).1.2
  have ht : 0 < q.t := by omega
  obtain ⟨strings,_,remove⟩ := InductionCatalog.consequences F L cat
  exact MarkedChart.construct.{u,v,w,i,u,r,o,a,l,b,c,d} (R := L.ops G.extension) (p := q)
    chart one ops h reflection ord ind (remove (G.key ψ)).dualDim
    (low q.residual (q.proper ht).smaller)
    (L.proper_ind_unitary F below strings ψ (q.proper ht) _ (ops.normalized q ht))
    (common_marking (L := L) (ψ := ψ) (q := q) below cat nt ops A one h)

end LocalSystem
end Langlands.Endoscopy.Classification
