import Langlands.Endoscopy.Classification.ResidualPrincipalAction
import Langlands.Endoscopy.Classification.ResidualMarking
import Langlands.Endoscopy.Classification.ResidualDeterminant

/-! # Residual character comparisons when there are no new good places -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer Transfers ECR.Parabolic
open scoped Classical
universe u v w i g r o a l b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]

/-- The candidate character on full representatives, computed at the lower key. -/
def residualValue (s : A (B.P x).I) (f : B.S.Test (B.P x).group) : ℂ :=
  B.S.distribution (B.P p.residual) (B.packet p.residual) (project p.keep s) (C.residualMap f)

theorem residualValue_pad (s : A (B.P p.residual).I) (f : B.S.Test (B.P x).group) :
    C.residualValue (pad p.keep s) f =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s (C.residualMap f) := by
  rw [residualValue, project_pad]

/-- These data suffice for simultaneous comparison at all representatives
without a splitting of any of the ordinary inductions. -/
structure Comparison : Prop where
  noGood : p.NoGood
  principal : Nonempty (C.PrincipalContraction D)
  ordered : ∀ s, ∃ (R : C.PrincipalDescent D s)
    (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x (pad p.keep s)),
    A.Generated ∧ R.large.KernelRows

variable {C D}

namespace Comparison
variable (H : C.Comparison.{u,v,w,i,g,r,o,a,l,b,c,d} D)
include H

theorem first (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (h₁ : D.ECR1 p.residual) (f : SchwartzBruhat (D.gl x).glGroup.X)
    (h : B.S.ConnectedTest (B.P x).group) (hm : (D.L x).matching (D.L x).principal f h) :
    (D.L x).extendedTheta f = C.residualValue 0 h.val := by
  rw [residualValue, map_zero]
  exact H.principal.some.residual ind h₁ f h hm

private theorem padded (s : A (B.P x).I) : ∃ t, pad p.keep t = s :=
  ⟨project p.keep s, H.noGood.pad_project s⟩

theorem transfer (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) s f) :
    ∃ (n : ℕ) (h : Fin n → (D.E x s).Tests), MatchesSum (D.E x s) f h := by
  obtain ⟨t,rfl⟩ := H.padded s
  obtain ⟨R,A,hg,hk⟩ := H.ordered t
  have ev : R.Evaluation := PrincipalDescent.Evaluation.of_image A hg hk
  obtain ⟨n,h,he,_⟩ := ev.sums f hf
  exact ⟨n,h,(R.large.matchesSum_iff R.upper hf h).mpr he⟩

set_option maxHeartbeats 800000 in
theorem second [∀ z, Small.{a} (D.L z).Coset]
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (h₂ : D.ECR2 p.residual) (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) s f) (n : ℕ) (h : Fin n → (D.E x s).Tests)
    (hm : MatchesSum (D.E x s) f h) :
    ∑ j, (D.E x s).value (h j) = C.residualValue s f := by
  obtain ⟨t,rfl⟩ := H.padded s
  obtain ⟨R,A,hg,hk⟩ := H.ordered t
  rw [residualValue_pad]
  have e := hk.of_overlap R.upper R.F.pos R.F.neg A hg (R.on_overlap ind (h₂ t)) hf hm
  rw [LinearMap.comp_apply, occurrenceForm_apply] at e
  exact e

theorem even (hy : B.DetSupport p.residual) (he : B.C.kind (B.P x).group = .evenO)
    (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : B.S.OnComponent ((B.P x).family.det s + 1) f) : C.residualValue s f = 0 := by
  obtain ⟨t,rfl⟩ := H.padded s
  rw [residualValue_pad]
  rw [p.alignment.det] at hf
  exact hy (p.residual_kind.trans he) t _ (C.residual_onComponent hf)

variable [SecondCountableTopology (B.group p.residual).X]

theorem action (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (M : B.ComponentAction x p.residual p.keep (p.ind T P)) : M.value = C.residualValue := by
  funext s f
  obtain ⟨t,rfl⟩ := H.padded s
  rw [residualValue_pad]
  exact action_pad.{u,v,w,i,g,r,o,l} (B := B) (x := x) (p := p) (T := T) (P := P) M C ord t f

set_option maxHeartbeats 800000 in
/-- Assigning the constructed decomposition identifies all the proposed values. -/
theorem assigned (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    {I : p.MatrixOfClasses} (U : p.Unmarked T P I)
    (ha : (H.noGood.covered.decomposition U).Assigned) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) (B.packet x) s f = C.residualValue s f := by
  have adm : ∀ c : p.Class, IsAdmissible (p.ind T P c) :=
    fun c => P.admissible_ind C.coords.compact (p.inducing_admissible T c)
  let M := Covered.action.{u,v,w,i,g,max g r,o} (p := p) (T := T) (P := P) H.noGood.covered U adm
  let d := Covered.marking.{u,v,w,i,g,max g r,o} (p := p) (T := T) (P := P) H.noGood.covered U adm
  have he : d.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _) := ha
  exact (distribution_of_matches (B := B) he s f).trans ((d.distribution s f).trans
    (congrFun (congrFun (H.action ord M) s) f))

set_option maxHeartbeats 800000 in
/-- The residual relations pass to the table entry assigned by the scalar marking. -/
theorem relations [∀ z, Small.{a} (D.L z).Coset]
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (h₁ : D.ECR1 p.residual) (h₂ : D.ECR2 p.residual) (hy : B.DetSupport p.residual)
    {I : p.MatrixOfClasses} (U : p.Unmarked T P I)
    (ha : (H.noGood.covered.decomposition U).Assigned) :
    D.ECR1 x ∧ D.ECR2 x ∧ B.DetSupport x := by
  refine ⟨?_, ?_, ?_⟩
  · intro f h hm
    exact (H.first ind h₁ f h hm).trans (H.assigned ord U ha 0 h.val).symm
  · intro s f hf t hm
    have hs : MatchesSum (D.E x s) f (fun _ : Fin 1 => t) := by
      rw [MatchesSum, Fin.sum_univ_one]
      exact hm
    have e := H.second ind h₂ s f hf 1 _ hs
    rw [Fin.sum_univ_one] at e
    exact e.trans (H.assigned ord U ha s f).symm
  · intro he s f hf
    exact (H.assigned ord U ha s f).trans (H.even hy he s f hf)

end Comparison
end Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
