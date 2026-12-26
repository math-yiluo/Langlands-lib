import Langlands.Stabilization.Global.LiftedAverage
import Langlands.Analysis.TraceClassIdealProof

/-! # Transport of lifted traces and averaging -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open MeasureTheory Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe i z y b l

namespace LiftedTrace
variable {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
  {M : HaarData H} {N : HaarData H'} {Q : Submodule ℂ (H → ℂ)} {V : Submodule ℂ (H' → ℂ)}

private theorem onePullback (ideal : TraceClassIdealStatement.{y,y})
    (lin : OperatorTraceLinearityStatement.{y}) (cyc : OperatorTraceCyclicityStatement.{b,y})
    (T : LiftedTrace.{y} M Q) (S : LiftedTrace.{b} N V) (r : S.extension)
    (σ : H ≃ₜ* H') (a c : ℂ) (h : T.Transport S r σ a) (f : V) :
    letI := M.measurable
    ∃ A : T.induction.V →L[ℂ] T.induction.V, IsTraceClass A ∧
      operatorTrace A = c * (a * S.atLift r f) ∧ ∀ ξ,
      let φ := fun x => (c * f.val (σ x)) • T.R T.lift (T.induction.π x ξ)
      Integrable φ M.vol ∧ (∫ x, φ x ∂M.vol) = A ξ := by
  let := M.measurable
  let := N.measurable
  let := M.borel
  let := N.borel
  obtain ⟨hσ,I,hI⟩ := h
  let B := I.toContinuousLinearMap
  let C := I.symm.toContinuousLinearMap
  let L := B.comp (S.R r)
  let D := S.induction.act f
  have hh := cyc _ _ ((S.R r).comp D) B C
    (isTraceClass_postcomp D (S.R r) (S.induction.traceClass f))
  have hL : ((S.R r).comp D).comp (C.comp B) = (S.R r).comp D := by
    ext ξ
    change S.R r (D (I.symm (I ξ))) = S.R r (D ξ)
    rw [I.symm_apply_apply]
  have he : operatorTrace ((L.comp D).comp C) = S.atLift r f := hh.2.2.trans (congrArg _ hL)
  refine ⟨(c * a) • ((L.comp D).comp C), (ideal _ T.induction.V).2.2.1 _ _ hh.1, ?_, ?_⟩
  · rw [(lin _).2.2 _ ((L.comp D).comp C) hh.1, he, mul_assoc]
  intro ξ
  obtain ⟨η,rfl⟩ := I.surjective ξ
  let ψ := fun x => f.val x • S.induction.π x η
  have hψ : Integrable ψ N.vol := S.induction.integrable f η
  have heq : (fun x => (c * f.val (σ x)) • T.R T.lift (T.induction.π x (I η))) =
      fun x => (c * a) • L (ψ (σ x)) := by
    funext x
    rw [hI]
    dsimp only [ψ]
    rw [map_smul, ← mul_smul, ← mul_smul, mul_right_comm]
    rfl
  dsimp only
  rw [heq]
  refine ⟨(hσ.integrable_comp_of_integrable (L.integrable_comp hψ)).smul (c * a), ?_⟩
  rw [integral_smul, hσ.integral_comp σ.toHomeomorph.measurableEmbedding (fun x => L (ψ x)),
    L.integral_comp_comm hψ]
  change (c * a) • L (∫ x, ψ x ∂N.vol) = (c * a) • L (D (I.symm (I η)))
  rw [I.symm_apply_apply, show D η = _ from S.induction.integrated f η]

private theorem finiteTrace (ideal : TraceClassIdealStatement.{y,y})
    (lin : OperatorTraceLinearityStatement.{y}) {E : Type y} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {J : Type} (A : J → E →L[ℂ] E)
    (ha : ∀ j, IsTraceClass (A j)) (s : Finset J) :
    IsTraceClass (∑ j ∈ s, A j) ∧ operatorTrace (∑ j ∈ s, A j) = ∑ j ∈ s, operatorTrace (A j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨(ideal E E).1, (lin E).1⟩
  | @insert j s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, (lin E).2.1 _ _ (ha j) ih.1, ih.2]
    exact ⟨(ideal E E).2.1 _ _ (ha j) ih.1, rfl⟩

private theorem pullbacks (ideal : TraceClassIdealStatement.{y,y})
    (lin : OperatorTraceLinearityStatement.{y}) (cyc : OperatorTraceCyclicityStatement.{b,y})
    (T : LiftedTrace.{y} M Q) {J : Type} [Fintype J] (S : J → LiftedTrace.{b} N V)
    (r : ∀ j, (S j).extension) (σ : J → H ≃ₜ* H') (a c : J → ℂ)
    (h : ∀ j, T.Transport (S j) (r j) (σ j) (a j)) (f : J → V) (g : Q)
    (hg : ∀ x, g.val x = ∑ j, c j * (f j).val (σ j x)) :
    T.value g = ∑ j, c j * (a j * (S j).atLift (r j) (f j)) := by
  let := M.measurable
  choose A ha he hint using fun j => onePullback ideal lin cyc T (S j) (r j) (σ j) (a j) (c j)
    (h j) (f j)
  have hop : T.R T.lift ∘L T.induction.act g = ∑ j, A j := by
    ext ξ
    let φ := fun j x => (c j * (f j).val (σ j x)) • T.R T.lift (T.induction.π x ξ)
    have hp (j) : Integrable (φ j) M.vol := (hint j ξ).1
    rw [ContinuousLinearMap.comp_apply, T.induction.integrated,
      ← (T.R T.lift).integral_comp_comm (T.induction.integrable g ξ),
      sum_apply]
    refine Eq.trans ?_ ((integral_finsetSum Finset.univ (fun j _ => hp j)).trans
      (Finset.sum_congr rfl fun j _ => (hint j ξ).2))
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul, hg, Finset.sum_smul]
  unfold value
  rw [hop, (finiteTrace ideal lin A ha _).2]
  exact Finset.sum_congr rfl fun j _ => he j

end LiftedTrace

theorem liftedAverage : LiftedAverageStatement.{i,z,y,b,l} := by
  intro ideal lin cyc
  refine ⟨?_, ?_⟩
  · intro H H' _ _ _ _ M N Q V T J _ S
    exact LiftedTrace.pullbacks ideal lin cyc T S
  intro fourier trace H _ _ M Q U I A T D f
  refine ⟨D.symmetric f, fun i => ?_⟩
  have hr (r : Σ j, ↥(A.block j).selected) :
      (D.B r.1).total.atLift (D.lift r.1 r.2) f = A.raw r f := by
    rw [(fourier trace (D.B r.1)).1]
    unfold StandardTraces.raw
    rw [← (D.label r.1).sum_comp]
    exact Finset.sum_congr rfl fun a _ => by rw [D.dual, D.composition]
  have h := LiftedTrace.pullbacks ideal lin cyc (T i) (fun ω => (D.B (A.row i ω).1).total)
    (fun ω => D.lift _ (A.row i ω).2) A.action (fun _ => 1)
    (fun _ => (Fintype.card A.Ω : ℂ)⁻¹) (D.transport i) (fun _ => f)
    ⟨A.average f,D.symmetric f⟩ (fun x => Finset.mul_sum _ (fun ω => f.val (A.action ω x)) _)
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [one_mul, hr (A.row i ω)]

end Langlands.Stabilization.Global
