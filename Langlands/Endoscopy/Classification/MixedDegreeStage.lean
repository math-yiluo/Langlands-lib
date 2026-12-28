import Langlands.Endoscopy.Classification.MixedGenerators

/-! # Mixed packet comparisons across all families at one standard degree -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open HarmonicAnalysis Packet Langlands.Weil.Local SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i r o a l b c d
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F))

/-- Mixed outputs before the late step. Positivity is included away from
isolated parameters. -/
structure MixedOutput (G : Index (Quadratic (localWeilGroup F))) (ψ : G.Param) : Prop where
  relations : L.Relations G ψ
  even : (L.table G.extension).EvenAction (G.key ψ)
  constant : ((L.table G.extension).packet (G.key ψ)).ConstantOnFibers
  scalar : (L.ops G.extension).Scalar (G.key ψ)
  proper : ¬ (L.table G.extension).DistinctGood (G.key ψ) →
    (L.ops G.extension).NormalizedInduction (G.key ψ) ∧ (L.table G.extension).UnitaryMembers (G.key ψ)

/-- The first five steps of the component induction and comparison data
at the remaining parameters. The trace identities for parabolic induction
are common to all groups. -/
structure MixedDegree (N : ℕ) : Prop where
  restricted : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → C.restricted G
  tempered : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → C.restricted G → (L.componentClaims C).TemperedStage G
  co : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    let A := L.componentClaims C
    A.Hypothesis1104 G → A.LeviPackets G → A.Hypothesis511 G → A.CoStage G
  prepare : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    let A := L.componentClaims C
    A.Hypothesis1104 G → A.CoStage G → A.BridgeInputs G
  bridge : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    let A := L.componentClaims C
    A.Hypothesis1104 G → A.CoStage G → A.BridgeInputs G → A.CoRelations G
  ordinary : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u r}
  twisted : ParabolicChart.InductionTraceStatement.{u,u,max u r,max u r}
  mixed : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    let A := L.componentClaims C
    A.Below G → C.restricted G → A.TemperedStage G → A.CoStage G → A.CoRelations G →
    ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ →
    L.TowerStrings F G.extension ∧
      ((L.ops G.extension).ResidualRoute.{u,v,w,i,u,r,o,a,l,b,c,d} (G.key ψ) ordinary ∨
        ∃ f, (L.ops G.extension).TraceRoute.{u,v,w,i,u,r,o,a,b,c,d} (G.key ψ) f)

namespace MixedDegree
variable {L C} {N : ℕ} {G : Index (Quadratic (localWeilGroup F))}
    (T : L.MixedDegree.{u,v,w,i,r,o,a,l,b,c,d} C N)
    (eq : G.degree = N) (below : (L.componentClaims C).Below G)
include T eq below

private theorem early : C.restricted G ∧ (L.componentClaims C).TemperedStage G ∧
    (L.componentClaims C).CoStage G ∧ (L.componentClaims C).CoRelations G := by
  have E : L.ComponentEarly C G :=
    ⟨fun H e => T.restricted H (e.trans eq), fun H e => T.tempered H (e.trans eq)⟩
  obtain ⟨h,levi,temp⟩ := L.componentBoundary C G below E
  have co := T.co G eq h levi ((L.componentHypothesis511_iff C G).mpr temp)
  have res := T.restricted G eq below
  exact ⟨res,T.tempered G eq below res,co,T.bridge G eq h co (T.prepare G eq h co)⟩

/-- Only the second projection uses same-degree principal comparisons. -/
theorem separate (ψ : G.Param) (ht : ¬ G.Tempered ψ) (hc : ¬ G.CoTempered ψ) :
    (L.transfer G.extension).ECR1 (G.key ψ) ∧
    ((∀ y : Key G.extension, y.G.degree = G.degree → (L.transfer G.extension).ECR1 y) →
      L.MixedOutput G ψ) := by
  obtain ⟨res,temp,co,bridge⟩ := T.early eq below
  obtain ⟨strings,route⟩ := T.mixed G eq below res temp co bridge ψ ht hc
  let B := L.table G.extension
  have hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b := by
    obtain ⟨_,_,M,_⟩ := strings
    exact fun b => (M.dual G rfl b).dim
  rcases route with h | ⟨f,h⟩
  · obtain ⟨first,unitary,later⟩ := L.residual_stage below strings T.twisted hd h
    refine ⟨first,fun same => ?_⟩
    obtain ⟨rel,even,constant,scalar,proper⟩ := later same
    exact ⟨rel,even,constant,scalar,fun _ => ⟨proper,unitary⟩⟩
  refine ⟨h.first,fun same => ?_⟩
  have lower {K : Option (Quadratic (localWeilGroup F))} (y : Key K)
      (hy : y.G.Smaller G) : (L.transfer K).ECR1 y := by
    obtain ⟨H,rfl,φ⟩ := y
    obtain ⟨_,_,_,_,_,_,_,allH,_⟩ := below H hy
    exact (allH φ).1.2.1
  have tests := h.normalized hd fun y hy => (Nat.lt_or_eq_of_le hy).elim (lower y) (same y)
  have selected := selected_of_strings below strings hd tests h.source.positive
  obtain ⟨rel,even,constant,scalar,proper⟩ := selected_relations (L := L) (G := G) (ψ := ψ) selected
  refine ⟨rel,even,constant,scalar,fun hn => ⟨proper hn,?_⟩⟩
  obtain ⟨q,hq⟩ := h.source.positive hn
  have hu := L.proper_ind_unitary F below strings ψ (q.proper hq) _ (tests.normalized q hq)
  exact (tests.positive hd q hq hu).2

/-- Complete the principal comparisons across all indices first. -/
theorem first {K : Option (Quadratic (localWeilGroup F))} (y : Key K) (hy : y.G.degree = G.degree) :
    (L.transfer K).ECR1 y := by
  obtain ⟨H,rfl,φ⟩ := y
  have lower : (L.componentClaims C).Below H := fun J hj => below J (Nat.lt_of_lt_of_eq hj hy)
  have e : H.degree = N := hy.trans eq
  obtain ⟨_,temp,_,bridge⟩ := T.early e lower
  by_cases ht : H.Tempered φ
  · exact (temp φ ht).1.1.2.1
  by_cases hc : H.CoTempered φ
  · exact (bridge φ hc).1.2.1
  exact (T.separate e lower φ ht hc).1

theorem output (ψ : G.Param) (ht : ¬ G.Tempered ψ) (hc : ¬ G.CoTempered ψ) :
    L.MixedOutput G ψ := (T.separate eq below ψ ht hc).2 (T.first eq below)

theorem allParameters (H : Index (Quadratic (localWeilGroup F))) (e : H.degree = N) :
    (L.componentClaims C).AllParameters H := by
  have lower : (L.componentClaims C).Below H := fun J hj =>
    below J (Nat.lt_of_lt_of_eq hj (e.trans eq.symm))
  obtain ⟨_,temp,_,bridge⟩ := T.early e lower
  intro φ
  by_cases ht : H.Tempered φ
  · exact (temp φ ht).1
  by_cases hc : H.CoTempered φ
  · exact bridge φ hc
  exact (T.output e lower φ ht hc).relations

end MixedDegree

/-- Supply the general field of the component induction without any input
from the late steps at the current degree. -/
theorem steps_of_mixedDegree (T : ∀ N, L.MixedDegree.{u,v,w,i,r,o,a,l,b,c,d} C N)
    (late : ∀ G, let A := L.componentClaims C
      A.Below G → A.AllParameters G → A.unitarityInput G)
    (unitary : ∀ G, let A := L.componentClaims C
      A.Below G → A.AllParameters G → A.unitarityInput G → A.UnitaryStage G)
    (finalComparison : ∀ G, let A := L.componentClaims C
      A.Below G → C.restricted G → A.AllParameters G → A.UnitaryStage G → A.spectral G) :
    (L.componentClaims C).Steps :=
  { restricted := fun G => (T G.degree).restricted G rfl
    tempered := fun G => (T G.degree).tempered G rfl
    co := fun G => (T G.degree).co G rfl
    prepare := fun G => (T G.degree).prepare G rfl
    bridge := fun G => (T G.degree).bridge G rfl
    general := fun G below _ _ _ _ ψ ht hc => ((T G.degree).output rfl below ψ ht hc).relations
    late := late
    unitarity := unitary
    finalComparison := finalComparison }

end Langlands.Endoscopy.Classification.LocalSystem
