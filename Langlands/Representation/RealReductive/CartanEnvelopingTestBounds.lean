import Langlands.Algebra.UniversalEnvelopingWordSpan
import Langlands.Representation.RealReductive.CartanTestEvaluation

/-!
# Graph norm bounds for enveloping operators on tests

The enveloping filtration expresses each operator as a finite linear
combination of derivative words. The graph norm of the shifted Cartan sum
of squares therefore bounds both its `L²` norm and its point values.
-/

noncomputable section

open Function Langlands.Algebra.UniversalEnveloping Langlands.Analysis.SumOfSquares
  Langlands.LinearLieGroup MeasureTheory Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "D₀" => R.smoothTestFunctions
local notation "T" => fun i => R.invariantTestDerivative (B.sumOfSquaresDirection i)
local notation "P" => B.shiftedCartanTestAction

/-- The complex basis given by the horizontal and compact real directions. -/
def sumOfSquaresComplexBasis : Module.Basis B.SumOfSquaresIndex ℂ R.complexLieAlgebra :=
  B.sumOfSquaresBasis.baseChange ℂ

theorem envelopingTestAction_word_sumOfSquaresComplexBasis (w : List B.SumOfSquaresIndex) :
    R.envelopingTestAction (word ℂ R.complexLieAlgebra (w.map B.sumOfSquaresComplexBasis)) =
      wordProduct T w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, word_cons, map_mul, wordProduct_cons, ih]
    simp only [
      sumOfSquaresComplexBasis, Module.Basis.baseChange_apply, B.sumOfSquaresBasis_apply,
      invariantTestDerivative]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular]

local notation "j" => R.smoothTestToL2 μ
local notation "e" => R.smoothTestL2Equiv μ
local notation "X" => B.sumOfSquaresTestDerivative μ

section OpenPositive

variable [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]

private theorem exists_list_map_of_forall_mem_range {α β : Type*} (q : α → β) (l : List β)
    (hl : ∀ x ∈ l, x ∈ range q) : ∃ w : List α, w.map q = l ∧ w.length = l.length := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨i, rfl⟩ := hl x List.mem_cons_self
    obtain ⟨w, hw, hlen⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    exact ⟨i :: w, by simp only [List.map_cons, hw], by simp only [List.length_cons, hlen]⟩

/-- The `L²` norm of any enveloping operator of degree at most `m` is bounded
by the `L²` norm of the `m`-th power of the shifted Cartan sum of squares. -/
theorem exists_norm_envelopingTestAction_le_of_mem_degreeFiltration {m : ℕ} {u : U}
    (hu : u ∈ degreeFiltration ℂ R.complexLieAlgebra m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : D₀, ‖j (R.envelopingTestAction u f)‖ ≤ C * ‖j ((P ^ m) f)‖ := by
  classical
  let b := B.sumOfSquaresComplexBasis
  rw [← span_boundedWords_eq_degreeFiltration ℂ R.complexLieAlgebra (range b) b.span_eq] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, hle, rfl⟩ := hu
    obtain ⟨w, rfl, hlen⟩ := exists_list_map_of_forall_mem_range b l hl
    obtain ⟨C, hC, hbd⟩ := B.wordNorm_sumOfSquaresTestDerivative_le μ w.length
    refine ⟨C, hC, fun f => ?_⟩
    rw [B.envelopingTestAction_word_sumOfSquaresComplexBasis]
    have h := (norm_wordProduct_le_wordNorm X w.get (e f)).trans (hbd f)
    rw [List.ofFn_get, B.wordProduct_sumOfSquaresTestDerivative_smoothTestL2Equiv μ,
      coe_smoothTestL2Equiv] at h
    exact h.trans (mul_le_mul_of_nonneg_left (B.norm_shiftedCartanTestAction_pow_le μ
      (hlen.trans_le hle) f) hC)
  | zero =>
    exact ⟨0, le_rfl, fun f => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨C, hC, hu⟩ := hu
    obtain ⟨E, hE, hv⟩ := hv
    refine ⟨C + E, add_nonneg hC hE, fun f => ?_⟩
    rw [map_add R.envelopingTestAction, LinearMap.add_apply, map_add j, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hu f) (hv f))
  | smul z u _ hu =>
    obtain ⟨C, hC, hu⟩ := hu
    refine ⟨‖z‖ * C, mul_nonneg (norm_nonneg _) hC, fun f => ?_⟩
    rw [map_smul R.envelopingTestAction, LinearMap.smul_apply, map_smul j, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu f) (norm_nonneg _)

end OpenPositive

variable [μ.IsMulRightInvariant] [μ.IsHaarMeasure]

/-- Every fixed enveloping operator has a uniform point evaluation bound
in a graph norm of the shifted Cartan sum of squares. -/
theorem exists_norm_eval_envelopingTestAction_le (u : U) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : D₀) (g : G),
      ‖(R.envelopingTestAction u f : G → ℂ) g‖ ≤ C * ‖j ((P ^ m) f)‖ := by
  let n := Module.finrank ℝ R.lieAlgebra + 1
  let p : U := 1 - (B.horizontalSquareSum + B.compactCasimir)
  have hp : R.envelopingTestAction p = P := by
    simp only [p, map_sub, map_one, shiftedCartanTestAction, sumOfSquaresTestAction]
  obtain ⟨C, hC, hEval⟩ := B.exists_norm_eval_le_shiftedCartanTestAction_pow μ
  obtain ⟨m, hm⟩ := exists_mem_degreeFiltration ℂ R.complexLieAlgebra (p ^ n * u)
  obtain ⟨E, hE, hL2⟩ := B.exists_norm_envelopingTestAction_le_of_mem_degreeFiltration μ hm
  refine ⟨m, C * E, mul_nonneg hC hE, fun f g => ?_⟩
  have h := hL2 f
  rw [map_mul, map_pow, hp, Module.End.mul_apply] at h
  exact (hEval (R.envelopingTestAction u f) g).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hC)

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
