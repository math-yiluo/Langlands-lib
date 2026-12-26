import Langlands.Endoscopy.Classification.OriginTransfer
import Langlands.Endoscopy.Classification.ChartInductionProof

/-! # Proper packet unitarity from a single parabolic calculation -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local ECR.Parabolic SimultaneousTransfer MeasureTheory MeasureTheory.Measure
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
universe u v w i g r o a l

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    (R : D.Operators) {x : Key K}

/-- An ordinary trace calculation and linked tests at the residual Arthur
representative. No determinant action on either packet is required. -/
def OriginFormula (q : B.ProperInduction x) : Prop :=
  ∃ (P : ParabolicModel (B.group x).X (q.Levi R.linear))
    (A : GeneralLinearData.{u,v,w,l} B.C q.glBlocks) (I : q.MatrixOfClasses)
    (J : Induction A B.S (B.P q.residual) (B.P x) I),
    P.Normalized (B.group x) ∧ q.InductionTrace R.linear P J ∧ q.OriginTests D J

/-- Choose a single proper presentation. A normalized model for a
self-dual presentation already suffices by compatibility in ALIR. -/
def OriginInduction (x : Key K) : Prop :=
  (∃ q : B.Presentation x, 0 < q.t ∧ (R.model q).Normalized (B.group x)) ∨
    ∃ q : B.ProperInduction x, R.OriginFormula.{u,v,w,i,g,r,o,a,l} q

variable {R}

theorem origin_of_removal (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hd : ¬ B.DistinctGood x) (rem : B.PairRemoval x)
    (hn : ∀ q : B.Presentation x, q.t = 1 → (R.model q).Normalized (B.group x))
    (hf : ∀ q : B.ProperInduction x, q.t = 1 → ¬ (∀ j, B.C.dualConj (q.gl j) = q.gl j) →
      R.OriginFormula.{u,v,w,i,g,r,o,a,l} q) : R.OriginInduction.{u,v,w,i,g,r,o,a,l} x := by
  obtain ⟨q,hq⟩ := rem.proper hp ht hd
  by_cases he : ∀ j, B.C.dualConj (q.gl j) = q.gl j
  · exact .inl ⟨q.asPresentation he,q.positive,hn _ hq⟩
  exact .inr ⟨q,hf q hq he⟩

theorem OriginFormula.of_chart {q : B.ProperInduction x}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [SecondCountableTopology (B.group q.residual).X]
    [∀ j, SecondCountableTopology (R.linear.group (B.C.dim (q.gl j))).X]
    {P : ParabolicModel (B.group x).X (q.Levi R.linear)}
    (M : q.MatrixChart.{u,v,w,i,g,r,o,l} R.linear P)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (hg : ∀ z : (B.group x).X, modularCharacter z = 1)
    (ha : ∀ j (z : (R.linear.group (B.C.dim (q.gl j))).X), modularCharacter z = 1)
    (hh : ∀ z : (B.group q.residual).X, modularCharacter z = 1)
    (tests : q.OriginTests D (M.induction ord)) : R.OriginFormula.{u,v,w,i,g,r,o,a,l} q := by
  have hn : P.Normalized (B.group x) :=
    M.coords.normalized_product (fun j => R.linear.group (B.C.dim (q.gl j)))
      (B.group q.residual) (ContinuousMulEquiv.refl _) hg ha hh
  exact ⟨P,M.data,M.matrix,M.induction ord,hn,(M.compatible ord).inductionTrace ord,tests⟩

section Padic
variable {B : PacketTable.{u,v,w,i,u,max u r,o} K} {D : B.Transfers.{u,v,w,i,u,max u r,o,a}}
    {R : D.Operators} {x : Key K}

theorem OnePairCharts.origin (s : R.OnePairCharts.{u,v,w,i,r,o,a,l} x)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u r})
    (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ) (hd : ¬ B.DistinctGood x)
    (rem : B.PairRemoval x) : R.OriginInduction.{u,v,w,i,u,r,o,a,l} x := by
  obtain ⟨hf,hn⟩ := s.formulas ord rem
  apply origin_of_removal hp ht hd rem hn
  intro q hq he
  obtain ⟨_,_,P,A,I,J,hP,hi,hm⟩ := hf q hq he
  exact ⟨P,A,I,J,hP,hi,hm.origin⟩

end Padic
end PacketTable.Transfers.Operators

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}

/-- The only current packet relations used are at the chosen parameter. -/
theorem unitary_of_origin (below : (L.componentClaims C).Below G) (strings : L.TowerStrings F G.extension)
    {ψ : G.Param} (rel : L.Relations G ψ)
    (src : (L.ops G.extension).OriginInduction.{u,v,w,i,u,r,o,a,l} (G.key ψ)) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  have forms := L.proper_ind_unitary F below strings ψ
  rcases src with ⟨q,hq,hn⟩ | ⟨q,P,A,I,J,hP,hi,ht⟩
  · exact (L.ops G.extension).unitaryMembers_of_ind q rel.2.1
      (forms (q.proper hq) _ hn)
  have hu := forms q P hP
  obtain ⟨U⟩ := hi.unmarked_of_unitary hu
  have hs : (L.transfer G.extension).ECR2 q.residual := by
    suffices ∀ {K}, ∀ y : Key K, y.G.Smaller G → (L.transfer K).ECR2 y from
      this q.residual q.smaller
    rintro K ⟨H,rfl,φ⟩ hH
    obtain ⟨_,_,_,_,_,_,_,hall,_⟩ := below H hH
    exact (hall φ).1.2.2
  exact ht.unitary (rel.1.2.2 _) (hs _) U hu

end LocalSystem
end Langlands.Endoscopy.Classification
