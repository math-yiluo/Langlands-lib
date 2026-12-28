import Langlands.Endoscopy.Classification.ResidualMixed
import Langlands.Endoscopy.Classification.ResidualPacket

/-! # The residual branch in two stages at fixed degree -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis Packet SimultaneousTransfer Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a l b c d

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}

/-- Choose a proper presentation, prescribe its scalar marking and separate
principal contraction from the comparison with ordered factors. -/
def ResidualRoute (R : D.Operators) (x : Key K)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) : Prop :=
  ∃ (p : B.ProperInduction x) (P : ParabolicModel (B.group x).X (p.Levi R.linear))
    (_ : NonarchimedeanGroup (B.group x).X) (_ : SecondCountableTopology (B.group x).X)
    (_ : ∀ j, SecondCountableTopology (R.linear.group (B.C.dim (p.gl j))).X)
    (_ : SecondCountableTopology (B.group p.residual).X)
    (_ : ∀ z, SecondCountableTopology (D.gl z).glGroup.X) (_ : ∀ z, Small.{a} (D.L z).Coset)
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} R.linear P) (h : p.NoGood),
    P.Normalized (B.group x) ∧ (∀ hu, (C.induced ord hu h.covered).Assigned) ∧
    Nonempty (C.PrincipalContraction D) ∧ B.DetSupport p.residual ∧
    R.InductionOperators x ∧ C.WordReduction R ∧
    ((∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
      C.Comparison.{u,v,w,i,g,r,o,a,l,b,c,d} D)

theorem ResidualRoute.run {ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}}
    (A : R.ResidualRoute.{u,v,w,i,g,r,o,a,l,b,c,d} x ord)
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (lower : ∀ y : Key K, y.G.Smaller x.G → D.ECR1 y ∧ D.ECR2 y ∧ R.ALIR y)
    (forms : ∀ (q : B.ProperInduction x) (P : ParabolicModel (B.group x).X (q.Levi R.linear)),
      P.Normalized (B.group x) → ∀ c : q.Class, IsUnitarizable (q.ind R.linear P c)) :
    D.ECR1 x ∧ B.UnitaryMembers x ∧
      ((∀ y : Key K, y.G.degree = x.G.degree → D.ECR1 y) → R.SelectedMixed x) := by
  obtain ⟨p,P,hn,hx,hg,hr,hz,hs,C,h,hP,ha,⟨pc⟩,hy,ops,move,ordered⟩ := A
  have hu := forms p P hP
  obtain ⟨h₁,h₂,low⟩ := lower _ p.smaller
  refine ⟨C.induced_first ord hu ind h pc h₁ (ha hu),C.induced_unitary ord hu h.covered (ha hu),?_⟩
  intro same
  have H := ordered fun y le => (lt_or_eq_of_le le).elim (fun lt => (lower y lt).1) (same y)
  let U := C.splitting ord hu
  have tests := H.normalizedTests hd ord ind h₁ h₂ low hy U (ha hu) ops move
  have t := tests.supported hd fun q ht => forms (q.proper ht) _ (ops.normalized q ht)
  exact (H.selected hd ord hy hP U t).2

end PacketTable.Transfers.Operators

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F))
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}
    {ψ : G.Param}

/-- The smaller relations and positive forms both come from strict descent,
using the tower strings for the GL factors. -/
theorem residual_stage (below : (L.componentClaims C).Below G) (strings : L.TowerStrings F G.extension)
    {ord : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u r}}
    (ind : ParabolicChart.InductionTraceStatement.{u,u,max u r,max u r})
    (hd : ∀ b, (L.table G.extension).C.dim ((L.table G.extension).C.dualConj b) =
      (L.table G.extension).C.dim b)
    (A : (L.ops G.extension).ResidualRoute.{u,v,w,i,u,r,o,a,l,b,c,d} (G.key ψ) ord) :
    (L.transfer G.extension).ECR1 (G.key ψ) ∧ (L.table G.extension).UnitaryMembers (G.key ψ) ∧
      ((∀ y : Key G.extension, y.G.degree = G.degree → (L.transfer G.extension).ECR1 y) →
        L.Relations G ψ ∧ (L.table G.extension).EvenAction (G.key ψ) ∧
        ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers ∧
        (L.ops G.extension).Scalar (G.key ψ) ∧ (L.ops G.extension).NormalizedInduction (G.key ψ)) := by
  have lower {K : Option (Quadratic (localWeilGroup F))} (y : Key K) (hy : y.G.Smaller G) :
      (L.transfer K).ECR1 y ∧ (L.transfer K).ECR2 y ∧ (L.ops K).ALIR y := by
    obtain ⟨H,rfl,φ⟩ := y
    obtain ⟨_,_,_,_,_,_,_,allH,_⟩ := below H hy
    exact ⟨(allH φ).1.2.1,(allH φ).1.2.2,(allH φ).2⟩
  obtain ⟨first,unitary,next⟩ := A.run ind hd lower (L.proper_ind_unitary F below strings ψ)
  refine ⟨first,unitary,fun same => ?_⟩
  obtain ⟨rel,even,constant,scalar,proper⟩ := selected_relations (L := L) (G := G) (ψ := ψ) (next same)
  obtain ⟨q,_⟩ := A
  exact ⟨rel,even,constant,scalar,proper (fun h => @IsEmpty.false _ h.noProper q)⟩

end LocalSystem
end Langlands.Endoscopy.Classification
