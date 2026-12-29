import Langlands.Endoscopy.Classification.MarkedReflection

/-! # The one-pair marked branch of the general step -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer CoTempered CoTempered.OrderedResidual
open Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a l b c d

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- No scalar condition is imposed on a reflection for a new good type. -/
structure ReflectionScalars (R : D.Operators) (p : B.Presentation x) : Prop where
  bad : ∀ j, ¬ B.C.goodType (B.P x).group (p.gl j) → ∀ c : p.Class,
    R.pairedOp p c (p.reflGen j) = 1
  retained : ∀ j, B.C.goodType (B.P x).group (p.gl j) → ∀ k,
    p.gl j = (B.P p.residual).block k → ∀ (n : (B.packet p.residual).Occ) v,
      R.pairedOp p ((B.packet p.residual).toSupport n) (p.reflGen j) v =
        B.sign p.residual n (e k) • v

theorem ReflectionScalars.of_fresh (h : p.FreshBlocks) : R.ReflectionScalars p :=
  ⟨fun j hn => (hn (h.good j)).elim,fun j _ k he => (h.newType j k he).elim⟩

theorem ReflectionScalars.descent (h : R.ReflectionScalars p) (one : p.t = 1)
    (laws : R.ActionLaws p) : R.Descent p := by
  have uniq (i j : Fin p.t) : i = j := Fin.ext (by omega)
  apply laws.descent_of_reflections
  intro c
  refine ⟨?_,fun j hj => h.bad j hj c,fun j k _ => by rw [uniq j k],?_⟩
  · intro σ
    have he : p.permGen σ = 1 := by
      refine Prod.ext rfl (Presentation.Weyl.ext rfl ?_)
      exact Equiv.ext fun _ => uniq _ _
    rw [he,map_one]
  intro j hj k he
  obtain ⟨n,hn⟩ := c.property
  have eq : (B.packet p.residual).toSupport n = c := Subtype.ext hn
  subst c
  apply LinearMap.ext
  intro v
  exact (h.retained j hj k he n v).trans (laws.residual n (e k) v).symm

section Ordered
variable (ht : 0 < p.t) [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper ht).gl j))).X]
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]
    (C : (p.proper ht).MatrixChart.{u,v,w,i,g,r,o,l} R.linear (R.model p))

/-- Inputs for the second stage. The split reflection comparison is separate. -/
structure PairInputs : Prop where
  charts : ∀ s, ∃ (Y : D.OrderedCuts x s) (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x s),
    Geometry Y ∧ Y.KernelRows ∧ A.Generated
  contract : ∀ t, Nonempty (C.PrincipalDescent D t)
  exchange : ∀ s, ¬ p.OrientedPair s → D.Exchanges x s (s + z _)
  other : ∀ q : B.Presentation x, q ≠ p → 0 < q.t → ∀ (z : q.Word) f,
    let s := q.component z + (B.P x).sArthur
    D.OverlapTest x s f → R.value q z f = R.markedValue p s f

variable [SecondCountableTopology (B.group (p.proper ht).residual).X]
    [∀ z, Small.{a} (D.L z).Coset]

theorem PairInputs.comparisons (H : PairInputs.{u,v,w,i,g,r,o,a,l,b,c,d} ht C)
    (one : p.t = 1) (U : R.MarkedModel p) (reflections : R.ReflectionComparison p)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b) (hy : D.ECR2 p.residual)
    (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) :
    R.MarkedComparisons.{u,v,w,i,g,r,o,a,b,c,d} p := by
  have geo (s) (_ : p.OrientedPair s) : ∃ Y : D.OrderedCuts x s, Geometry Y ∧ Y.KernelRows := by
    obtain ⟨Y,_,g,h,_⟩ := H.charts s
    exact ⟨Y,g,h⟩
  have padded (t) : D.PairAt x U.packet (pad p.keep t) := by
    obtain ⟨Y⟩ := H.contract t
    intro f hf
    obtain ⟨h,hm,e⟩ := Y.on_overlap ind (hy t) f hf
    refine ⟨h,hm,?_⟩
    rw [U.distribution,U.padded ht C ord]
    exact e.trans (B.occurrenceForm_apply p.residual t (C.residualMap f))
  have all := reflections.all one U.models U.marking (central_det_evenO hd) first geo H.exchange padded
  refine ⟨H.charts,?_,H.other⟩
  intro s f hf
  obtain ⟨k,hk,e⟩ := all s f hf
  exact ⟨k,hk,e.trans (U.distribution s f)⟩

end Ordered

/-- A chosen positive presentation of length one with an assigned model.
Only `PairInputs` may use principal relations up to the current degree. -/
def MarkedRoute (R : D.Operators) (x : Key K)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) : Prop :=
  ∃ (p : B.Presentation x) (ht : 0 < p.t) (one : p.t = 1)
    (_ : NonarchimedeanGroup (B.group x).X) (_ : SecondCountableTopology (B.group x).X)
    (_ : ∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper ht).gl j))).X)
    (_ : SecondCountableTopology (B.group (p.proper ht).residual).X)
    (_ : ∀ z, SecondCountableTopology (D.gl z).glGroup.X) (_ : ∀ z, Small.{a} (D.L z).Coset)
    (C : (p.proper ht).MatrixChart.{u,v,w,i,g,r,o,l} R.linear (R.model p))
    (ops : R.InductionOperators x) (h : R.ReflectionScalars p),
    (∀ hu, (MarkedModel.of_matrix ht C ord hu (h.descent one (ops.laws p))).Assigned) ∧
    Nonempty (C.PrincipalContraction D) ∧ R.ReflectionComparison p ∧
    ((∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
      PairInputs.{u,v,w,i,g,r,o,a,l,b,c,d} ht C)

theorem MarkedRoute.run {ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}}
    (A : R.MarkedRoute.{u,v,w,i,g,r,o,a,l,b,c,d} x ord)
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (lower : ∀ y : Key K, y.G.Smaller x.G → D.ECR1 y ∧ D.ECR2 y)
    (forms : ∀ (q : B.ProperInduction x) (P : ParabolicModel (B.group x).X (q.Levi R.linear)),
      P.Normalized (B.group x) → ∀ c : q.Class, IsUnitarizable (q.ind R.linear P c)) :
    ∃ f, R.TraceRoute.{u,v,w,i,g,r,o,a,b,c,d} x f := by
  obtain ⟨p,ht,one,hn,hx,hg,hr,hz,hs,C,ops,h,assign,⟨pc⟩,refl,ordered⟩ := A
  have desc := h.descent one (ops.laws p)
  have hu := forms (p.proper ht) (R.model p) (ops.normalized p ht)
  let U := MarkedModel.of_matrix ht C ord hu desc
  obtain ⟨h₁,h₂⟩ := lower p.residual (p.proper ht).smaller
  refine ⟨R.markedValue p,?_⟩
  apply Models.route.{u,v,w,i,g,r,o,a,b,c,d} (p := p) (R := R) (M := U.M)
    U.models U.marking (assign hu) ht ops desc
  · intro f t hm
    have e := U.principal ht C ord ind pc h₁ f t hm
    rw [U.distribution,U.models.markedValue] at e
    exact e
  intro first
  exact PairInputs.comparisons ht C (ordered first) one U refl ord ind hd h₂ first

end PacketTable.Transfers.Operators

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F))
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}
    {ψ : G.Param}

theorem marked_stage (below : (L.componentClaims C).Below G) (strings : L.TowerStrings F G.extension)
    {ord : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u r}}
    (ind : ParabolicChart.InductionTraceStatement.{u,u,max u r,max u r})
    (A : (L.ops G.extension).MarkedRoute.{u,v,w,i,u,r,o,a,l,b,c,d} (G.key ψ) ord) :
    ∃ f, (L.ops G.extension).TraceRoute.{u,v,w,i,u,r,o,a,b,c,d} (G.key ψ) f := by
  have lower {K : Option (Quadratic (localWeilGroup F))} (y : Key K) (hy : y.G.Smaller G) :
      (L.transfer K).ECR1 y ∧ (L.transfer K).ECR2 y := by
    obtain ⟨H,rfl,φ⟩ := y
    obtain ⟨_,_,_,_,_,_,_,allH,_⟩ := below H hy
    exact (allH φ).1.2
  apply A.run ind _ lower (L.proper_ind_unitary F below strings ψ)
  obtain ⟨_,_,M,_⟩ := strings
  exact fun b => (M.dual G rfl b).dim

end LocalSystem
end Langlands.Endoscopy.Classification
