import Langlands.Endoscopy.Classification.OriginSpan
import Langlands.Endoscopy.Classification.OriginInduction

/-! # Unitarity from a chosen embedding and a span of matching pairs -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local SimultaneousTransfer MeasureTheory.Measure
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a l

/-- A continuous section realizes the Levi as a subspace of the parabolic. -/
theorem ParabolicModel.levi_second {X Y : Type g} [Group X] [TopologicalSpace X]
    [Group Y] [TopologicalSpace Y] [SecondCountableTopology X] (P : ParabolicModel X Y) :
    SecondCountableTopology Y := by
  have e : Function.LeftInverse P.project P.lift := P.section_eq
  have emb : Topology.IsEmbedding (fun y => (P.lift y : X)) :=
    Topology.IsEmbedding.subtypeVal.comp (e.isEmbedding P.contProject P.contLift)
  exact emb.isInducing.secondCountableTopology

private theorem product_second {X : Type g} [Group X] [TopologicalSpace X]
    [SecondCountableTopology X] {ι : Type} (A : ι → LocalGroup.{g}) (H : LocalGroup.{g})
    (P : ParabolicModel X ((∀ j, (A j).X) × H.X)) :
    SecondCountableTopology H.X ∧ ∀ j, SecondCountableTopology (A j).X := by
  have := P.levi_second
  have hp := isEmbedding_prodMkLeft (X := ∀ j, (A j).X) (1 : H.X)
  have hh := isEmbedding_prodMkRight (Y := H.X) (1 : ∀ j, (A j).X)
  refine ⟨hh.isInducing.secondCountableTopology, fun j => ?_⟩
  have e : Function.LeftInverse (Function.eval j : (∀ k, (A k).X) → (A j).X)
      (Pi.mulSingle (M := fun k => (A k).X) j) :=
    fun z => Pi.mulSingle_eq_same (M := fun k => (A k).X) j z
  have emb := e.isEmbedding (continuous_apply j)
    (continuous_mulSingle (A := fun k => (A k).X) j)
  exact (hp.comp emb).isInducing.secondCountableTopology

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    (R : D.Operators) {x : Key K}

/-- Existence of coordinates for one chosen proper presentation with the
required span. Only the ambient group needs a countability hypothesis. -/
def SpanningModel (q : B.ProperInduction x) : Prop :=
  ∃ (_ : NonarchimedeanGroup (B.group x).X) (_ : SecondCountableTopology (B.group x).X)
    (P : ParabolicModel (B.group x).X (q.Levi R.linear)) (M : q.OriginChart R.linear P),
    P.Normalized (B.group x) ∧
      letI := (product_second (fun j => R.linear.group (B.C.dim (q.gl j)))
        (B.group q.residual) P).2
      M.Spanned.{u,v,w,i,g,r,o,a,l} D

/-- The chosen presentation may instead carry the compatible operators. -/
def SpanningInduction (x : Key K) : Prop :=
  (∃ q : B.Presentation x, 0 < q.t ∧ (R.model q).Normalized (B.group x)) ∨
    ∃ q : B.ProperInduction x, R.SpanningModel.{u,v,w,i,g,r,o,a,l} q

variable {R}

theorem SpanningModel.of_chart {q : B.ProperInduction x}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    {P : ParabolicModel (B.group x).X (q.Levi R.linear)} (M : q.OriginChart R.linear P)
    (hg : ∀ z : (B.group x).X, modularCharacter z = 1)
    (ha : ∀ j (z : (R.linear.group (B.C.dim (q.gl j))).X), modularCharacter z = 1)
    (hh : ∀ z : (B.group q.residual).X, modularCharacter z = 1)
    (h : letI := (product_second (fun j => R.linear.group (B.C.dim (q.gl j)))
           (B.group q.residual) P).2
         M.Spanned.{u,v,w,i,g,r,o,a,l} D) : R.SpanningModel.{u,v,w,i,g,r,o,a,l} q := by
  have hn : P.Normalized (B.group x) :=
    M.coords.normalized_product (fun j => R.linear.group (B.C.dim (q.gl j)))
      (B.group q.residual) (ContinuousMulEquiv.refl _) hg ha hh
  exact ⟨inferInstance,inferInstance,P,M,hn,h⟩

theorem spanning_of_removal (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hd : ¬ B.DistinctGood x) (rem : B.PairRemoval x)
    (hn : ∀ q : B.Presentation x, q.t = 1 → (R.model q).Normalized (B.group x))
    (hf : ∀ q : B.ProperInduction x, q.t = 1 → ¬ (∀ j, B.C.dualConj (q.gl j) = q.gl j) →
      R.SpanningModel.{u,v,w,i,g,r,o,a,l} q) : R.SpanningInduction.{u,v,w,i,g,r,o,a,l} x := by
  obtain ⟨q,hq⟩ := rem.proper hp ht hd
  by_cases he : ∀ j, B.C.dualConj (q.gl j) = q.gl j
  · exact .inl ⟨q.asPresentation he,q.positive,hn _ hq⟩
  exact .inr ⟨q,hf q hq he⟩

open private nonarch from Langlands.Endoscopy.Classification.ChartInductionProof

section Padic
variable {B : PacketTable.{u,v,w,i,u,max u r,o} K} {D : B.Transfers.{u,v,w,i,u,max u r,o,a}}
    {R : D.Operators} {x : Key K}

theorem OnePairCharts.spanning (s : R.OnePairCharts.{u,v,w,i,r,o,a,l} x)
    (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ) (hd : ¬ B.DistinctGood x)
    (rem : B.PairRemoval x) : R.SpanningInduction.{u,v,w,i,u,r,o,a,l} x := by
  let := nonarch (B.group x)
  let := s.second
  apply spanning_of_removal hp ht hd rem
  · intro q ht
    obtain ⟨ha,hh,hc⟩ := s.marked q ht
    obtain ⟨dy,⟨C⟩⟩ := hc
    exact R.normalized_of_coordinates q C s.unimodular ha hh
  intro q ht hd
  obtain ⟨ha,hh,hs,hg,hc⟩ := s.unmarked q ht hd
  obtain ⟨C⟩ := hc
  exact SpanningModel.of_chart (R := R) C.chart.origin s.unimodular ha hh (C.chart.spanned C.tests)

end Padic
end PacketTable.Transfers.Operators

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}

theorem unitary_of_spanning (below : (L.componentClaims C).Below G) (strings : L.TowerStrings F G.extension)
    {ψ : G.Param} (rel : L.Relations G ψ)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u r})
    (src : (L.ops G.extension).SpanningInduction.{u,v,w,i,u,r,o,a,l} (G.key ψ)) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  have forms := L.proper_ind_unitary F below strings ψ
  rcases src with ⟨q,hq,hn⟩ | ⟨q,na,sc,P,M,hn,h⟩
  · exact (L.ops G.extension).unitaryMembers_of_ind q rel.2.1
      (forms (q.proper hq) _ hn)
  let B := L.table G.extension
  let T := (L.ops G.extension).linear
  obtain ⟨hs,hg⟩ := product_second (fun j => T.group (B.C.dim (q.gl j))) (B.group q.residual) P
  have hP : (L.transfer G.extension).ECR2 q.residual := by
    suffices ∀ {K}, ∀ y : Key K, y.G.Smaller G → (L.transfer K).ECR2 y from
      this q.residual q.smaller
    rintro K ⟨H,rfl,φ⟩ hH
    obtain ⟨_,_,_,_,_,_,_,hall,_⟩ := below H hH
    exact (hall φ).1.2.2
  have comp := PacketTable.ProperInduction.OriginChart.Spanned.comparison
    (C := M) h (rel.1.2.2 _) (hP _)
  exact (comp.induction ord).2 (forms q P hn)

end LocalSystem
end Langlands.Endoscopy.Classification
