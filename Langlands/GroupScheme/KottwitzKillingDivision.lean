import Langlands.GroupScheme.KottwitzKillingDivisionStatement
import Langlands.GroupScheme.SpecialLinearKillingRestriction
import Langlands.Algebra.TraceZeroInnerComparison

/-! # Trace decomposition of one pair of ambient Killing restrictions -/

noncomputable section
open scoped TensorProduct
open Module
universe u
namespace Langlands.GroupScheme
open CentralSimple KottwitzHilbert

private theorem pullback_baseChange {K L S A : Type u} [Field K] [Field L] [Algebra K L]
    [AddCommGroup S] [Module K S] [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]
    (i : S →ₗ[K] A) (x y : L ⊗[K] S) :
    LinearMap.BilinForm.baseChange L ((killingForm K A).compl₁₂ i i) x y =
      killingForm L (L ⊗[K] A) (i.baseChange L x) (i.baseChange L y) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a s =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hy hy' => simp only [map_add, hy, hy']
    | tmul b t => simp [killingForm, LinearMap.compl₁₂_apply]

set_option maxHeartbeats 800000 in
/-- Comparison of one pair of corresponding Killing restrictions by the
transferred division generator of the trace decomposition. -/
theorem kottwitzKillingDivision : KottwitzKillingDivisionStatement.{u} := by
  intro K E V D L A C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hv S T i j hi hb
    e F hc hz
  let B : LinearMap.BilinForm K S := (killingForm K A).compl₁₂ i i
  let q : T → K := fun y => killingForm K C (j y) (j y)
  have hB : B ≠ 0 := specialLinear_killing_ne_zero hv i hi hb
  have hs (x y : S) : B x y = B y x := LieModule.traceForm_comm K A A (i x) (i y)
  have hbr (x y z a b : S) (ha : a.val = x.val * y.val - y.val * x.val)
      (hb' : b.val = y.val * z.val - z.val * y.val) : B a z = B x b := by
    change killingForm K A (i a) (i z) = killingForm K A (i x) (i b)
    rw [hb x y a ha, hb y z b hb']
    exact LieModule.traceForm_apply_lie_apply K A A _ _ _
  have hq (x : T) : ∃ z : L ⊗[K] S,
      (S.subtype.restrictScalars K).baseChange L z = e (1 ⊗ₜ[K] x.val) ∧
      algebraMap K L (q x) = B.baseChange L z z := by
    obtain ⟨z, he, hF⟩ := hz x
    refine ⟨z, he, ?_⟩
    rw [show B = (killingForm K A).compl₁₂ i i from rfl, pullback_baseChange,
      hF, LieAlgebra.killingForm_of_equiv_apply]
    simp [q, killingForm, Algebra.algebraMap_eq_smul_one]
  obtain ⟨l, hl, htr, hred⟩ := traceZeroInnerComparison hd e hc B q hB hs hbr hq
  have H := (TraceDecomposition.division E D V hd).transfer l hl
  have heq : (fun x : S => killingForm K A (i x) (i x)) =
      l ∘ (fun x : S => LinearMap.trace E V (x.val ^ 2)) := by
    funext x
    rw [Function.comp_apply, pow_two]
    exact htr x x
  have heq' : q = l ∘ (fun y : T => reducedTraceLinear E D (y.val ^ 2)) := funext hred
  rw [← heq, ← heq'] at H
  exact H

end Langlands.GroupScheme
