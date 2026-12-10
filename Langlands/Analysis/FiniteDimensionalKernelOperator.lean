import Langlands.Analysis.ContinuousKernelHilbertSchmidt
import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Analysis.TraceClassKernelDiagonalProof
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Continuous kernels with finite-dimensional Hilbert space values

A finite matrix of continuous scalar kernels defines a Hilbert–Schmidt operator on
vector-valued `L²`. If the operator is trace class, rectangular trace cyclicity and
the scalar diagonal theorem give the integral of the fibrewise trace.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.OperatorIdeals

universe uX uE

variable {X : Type uX} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure X) [IsFiniteMeasure μ] (B : C(X × X, E →L[ℂ] E))

omit [CompleteSpace E] in
/-- Every row of a continuous bounded kernel can be integrated against an `L²` vector. -/
theorem integrable_continuousKernel_apply (v : Lp E 2 μ) (x : X) :
    Integrable (fun y => B (x, y) (v y)) μ :=
  (ContinuousLinearMap.id ℂ (E →L[ℂ] E)).integrable_of_bilin_of_bdd_left ‖B‖
    ((B.curry x).continuous.stronglyMeasurable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (B.curry x))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => B.norm_coe_le_norm (x, y))
    ((Lp.memLp v).integrable (by norm_num))

variable [FiniteDimensional ℂ E]

private abbrev BasisIndex (E : Type uE) [AddCommGroup E] [Module ℂ E] :=
  Fin (Module.finrank ℂ E)

private abbrev basis (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] := stdOrthonormalBasis ℂ E

private def coefficient (i : BasisIndex E) : E →L[ℂ] ℂ :=
  innerSL ℂ (basis E i)

private def inclusion (i : BasisIndex E) : ℂ →L[ℂ] E :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (basis E i)

private def coefficientLp (i : BasisIndex E) : Lp E 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (coefficient (E := E) i).compLpL 2 μ

private def inclusionLp (i : BasisIndex E) : Lp ℂ 2 μ →L[ℂ] Lp E 2 μ :=
  (inclusion (E := E) i).compLpL 2 μ

private def kernelEntry (i j : BasisIndex E) : C(X × X, ℂ) :=
  ⟨fun p => ⟪basis E i, B p (basis E j)⟫_ℂ,
    continuous_const.inner (B.continuous.clm_apply continuous_const)⟩

private def entryOperator (i j : BasisIndex E) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp (continuousKernelProfile μ (kernelEntry B i j))

omit [CompleteSpace E] in
private theorem entryOperator_ae_apply (i j : BasisIndex E) (v : Lp ℂ 2 μ) :
    (entryOperator μ B i j v : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, kernelEntry B i j (x, y) * v y ∂μ := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
    (continuousKernelProfile μ (kernelEntry B i j) v)] with x hx
  exact hx.trans (continuousKernelProfile_apply μ (kernelEntry B i j) v x)

private def kernelBlock (i j : BasisIndex E) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  (inclusionLp (E := E) μ i).comp ((entryOperator μ B i j).comp (coefficientLp (E := E) μ j))

/-- The operator of a continuous kernel on the `L²` space of a compact measured space with
finite-dimensional Hilbert space coefficients. -/
def finiteDimensionalKernelOperator : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  ∑ ij : BasisIndex E × BasisIndex E, kernelBlock μ B ij.1 ij.2

/-- The finite-dimensional kernel operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_finiteDimensionalKernelOperator :
    IsHilbertSchmidt (finiteDimensionalKernelOperator μ B) := by
  classical
  unfold finiteDimensionalKernelOperator
  have hblock (ij : BasisIndex E × BasisIndex E) :
      IsHilbertSchmidt (kernelBlock μ B ij.1 ij.2) := by
    exact isHilbertSchmidt_postcomp _ _
      (isHilbertSchmidt_precomp _ _
        (isHilbertSchmidt_continuousKernelProfile μ (kernelEntry B ij.1 ij.2) μ))
  generalize (Finset.univ : Finset (BasisIndex E × BasisIndex E)) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (isHilbertSchmidt_zero :
      IsHilbertSchmidt (0 : Lp E 2 μ →L[ℂ] Lp E 2 μ))
  | insert ij s hij ih =>
      rw [Finset.sum_insert hij]
      exact isHilbertSchmidt_add _ _ (hblock ij) ih

omit [CompleteSpace E] in
private theorem kernelBlock_ae_apply (i j : BasisIndex E) (v : Lp E 2 μ) :
    (kernelBlock μ B i j v : X → E) =ᵐ[μ]
      fun x => (∫ y, kernelEntry B i j (x, y) * coefficient (E := E) j (v y) ∂μ) • basis E i := by
  let w := coefficientLp (E := E) μ j v
  change ((inclusion (E := E) i).compLpL 2 μ (entryOperator μ B i j w) : X → E) =ᵐ[μ] _
  filter_upwards [(inclusion (E := E) i).coeFn_compLpL (entryOperator μ B i j w),
    entryOperator_ae_apply μ B i j w] with x hx hentry
  rw [hx, hentry]
  apply congrArg (inclusion (E := E) i)
  apply integral_congr_ae
  filter_upwards [(coefficient (E := E) j).coeFn_compLpL v] with y hy
  exact congrArg (kernelEntry B i j (x, y) * ·) hy

omit [CompleteSpace E] in
private theorem integrable_kernelEntry_mul (v : Lp E 2 μ) (x : X) (i j : BasisIndex E) :
    Integrable (fun y => kernelEntry B i j (x, y) * coefficient (E := E) j (v y)) μ :=
  (ContinuousLinearMap.mul ℂ ℂ).integrable_of_bilin_of_bdd_left ‖kernelEntry B i j‖
    (((kernelEntry B i j).curry x).memLp (p := 2) (μ := μ) ℂ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (kernelEntry B i j).norm_coe_le_norm (x, y))
    ((coefficient (E := E) j).integrable_comp ((Lp.memLp v).integrable (by norm_num)))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace E] in
private theorem sum_kernelEntries (p : X × X) (a : E) :
    (∑ ij : BasisIndex E × BasisIndex E,
      (kernelEntry B ij.1 ij.2 p * coefficient (E := E) ij.2 a) • basis E ij.1) = B p a := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ j : BasisIndex E, ⟪basis E j, a⟫_ℂ • B p (basis E j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← (basis E).sum_repr' (B p (basis E j)), Finset.smul_sum]
      simp only [kernelEntry, ContinuousMap.coe_mk, coefficient, innerSL_apply_apply,
        smul_smul, mul_comm]
    _ = B p a := by
      simp only [← map_smul, ← map_sum, (basis E).sum_repr']

/-- Evaluation of the finite-dimensional kernel operator as a Bochner integral almost
everywhere. -/
theorem finiteDimensionalKernelOperator_ae_apply (v : Lp E 2 μ) :
    (finiteDimensionalKernelOperator μ B v : X → E) =ᵐ[μ]
      fun x => ∫ y, B (x, y) (v y) ∂μ := by
  simp only [finiteDimensionalKernelOperator, sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun ij : BasisIndex E × BasisIndex E =>
    kernelBlock μ B ij.1 ij.2 v), ae_all_iff.2 (fun ij : BasisIndex E × BasisIndex E =>
    kernelBlock_ae_apply μ B ij.1 ij.2 v)] with x hx hblock
  rw [hx]
  let f (ij : BasisIndex E × BasisIndex E) (y : X) :=
    kernelEntry B ij.1 ij.2 (x, y) * coefficient (E := E) ij.2 (v y)
  have hblockIntegral (ij : BasisIndex E × BasisIndex E) :=
    (inclusion (E := E) ij.1).integral_comp_comm (integrable_kernelEntry_mul μ B v x ij.1 ij.2)
  simp only [hblock]
  calc
    _ = ∑ ij : BasisIndex E × BasisIndex E, ∫ y, inclusion (E := E) ij.1 (f ij y) ∂μ :=
      Finset.sum_congr rfl fun ij _ => (hblockIntegral ij).symm
    _ = ∫ y, B (x, y) (v y) ∂μ := by
      rw [← integral_finsetSum Finset.univ (fun ij _ =>
        (inclusion (E := E) ij.1).integrable_comp
          (integrable_kernelEntry_mul μ B v x ij.1 ij.2))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => sum_kernelEntries B (x, y) (v y))

private theorem coefficientLp_comp_kernelOperator_comp_inclusionLp (i j : BasisIndex E) :
    ((coefficientLp (E := E) μ i).comp (finiteDimensionalKernelOperator μ B)).comp
      (inclusionLp (E := E) μ j) = entryOperator μ B i j := by
  ext1 v
  apply Lp.ext
  let w := inclusionLp (E := E) μ j v
  change ((coefficient (E := E) i).compLpL 2 μ (finiteDimensionalKernelOperator μ B w) :
    X → ℂ) =ᵐ[μ] (entryOperator μ B i j v : X → ℂ)
  filter_upwards [(coefficient (E := E) i).coeFn_compLpL (finiteDimensionalKernelOperator μ B w),
    finiteDimensionalKernelOperator_ae_apply μ B w, entryOperator_ae_apply μ B i j v] with x hx hA hT
  rw [hx, hA, hT, ← (coefficient (E := E) i).integral_comp_comm
    (integrable_continuousKernel_apply μ B w x)]
  apply integral_congr_ae
  filter_upwards [(inclusion (E := E) j).coeFn_compLpL v] with y hy
  rw [show w y = v y • basis E j from hy]
  simp only [coefficient, kernelEntry, ContinuousMap.coe_mk, map_smul, innerSL_apply_apply,
    smul_eq_mul, mul_comm]

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [CompleteSpace E] [IsFiniteMeasure μ] in
private theorem sum_inclusionLp_comp_coefficientLp :
    (∑ i : BasisIndex E, (inclusionLp (E := E) μ i).comp (coefficientLp (E := E) μ i)) =
      ContinuousLinearMap.id ℂ (Lp E 2 μ) := by
  ext1 v
  apply Lp.ext
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  have hterm (i : BasisIndex E) :
      (inclusionLp (E := E) μ i (coefficientLp (E := E) μ i v) : X → E) =ᵐ[μ]
        fun x => ⟪basis E i, v x⟫_ℂ • basis E i := by
    filter_upwards [(inclusion (E := E) i).coeFn_compLpL (coefficientLp (E := E) μ i v),
      (coefficient (E := E) i).coeFn_compLpL v] with x hinc hcoeff
    exact hinc.trans (congrArg (inclusion (E := E) i) hcoeff)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : BasisIndex E =>
    inclusionLp (E := E) μ i (coefficientLp (E := E) μ i v)), ae_all_iff.2 hterm] with x hx hi
  rw [hx]
  simpa only [hi] using (basis E).sum_repr' (v x)

variable [SecondCountableTopology X]

/-- A trace-class operator of a continuous finite-dimensional kernel has trace equal to the
integral of its diagonal fibre traces. -/
theorem finiteDimensionalKernelOperator_trace
    (hA : IsTraceClass (finiteDimensionalKernelOperator μ B)) :
    Integrable (fun x => operatorTrace (B (x, x))) μ ∧
      operatorTrace (finiteDimensionalKernelOperator μ B) =
        ∫ x, operatorTrace (B (x, x)) ∂μ := by
  classical
  let A := finiteDimensionalKernelOperator μ B
  let term (i : BasisIndex E) :=
    A.comp ((inclusionLp (E := E) μ i).comp (coefficientLp (E := E) μ i))
  have hcyc (i : BasisIndex E) : IsTraceClass (entryOperator μ B i i) ∧ IsTraceClass (term i) ∧
      operatorTrace (entryOperator μ B i i) = operatorTrace (term i) := by
    rw [← coefficientLp_comp_kernelOperator_comp_inclusionLp μ B i i]
    exact operatorTraceCyclicity (Lp E 2 μ) (Lp ℂ 2 μ) A
      (coefficientLp (E := E) μ i) (inclusionLp (E := E) μ i) hA
  have htraceSum (s : Finset (BasisIndex E)) :
      IsTraceClass (∑ i ∈ s, term i) ∧
        operatorTrace (∑ i ∈ s, term i) = ∑ i ∈ s, operatorTrace (term i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, isTraceClass_zero, operatorTrace_zero, and_self]
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ⟨isTraceClass_add _ _ (hcyc i).2.1 ih.1,
          (operatorTrace_add _ _ (hcyc i).2.1 ih.1).trans (congrArg (_ + ·) ih.2)⟩
  have hsum : (∑ i, term i) = A := by
    rw [← ContinuousLinearMap.comp_finsetSum, sum_inclusionLp_comp_coefficientLp μ,
      ContinuousLinearMap.comp_id]
  have hdiag (i : BasisIndex E) :
      Integrable (fun x => kernelEntry B i i (x, x)) μ ∧
        operatorTrace (entryOperator μ B i i) = ∫ x, kernelEntry B i i (x, x) ∂μ := by
    exact traceClassContinuousKernelDiagonal X μ (entryOperator μ B i i)
      (fun x y => kernelEntry B i i (x, y)) (hcyc i).1
      ((kernelEntry B i i).memLp (p := 2) (μ := μ.prod μ) ℂ)
      (entryOperator_ae_apply μ B i i)
      (Filter.Eventually.of_forall fun _ => (kernelEntry B i i).continuous.continuousAt)
  have hfibre (x : X) : operatorTrace (B (x, x)) = ∑ i, kernelEntry B i i (x, x) :=
    operatorTrace_eq_sum_diagonal (basis E) (B (x, x))
  refine ⟨?_, ?_⟩
  · simp only [hfibre]
    exact integrable_finsetSum Finset.univ (fun i _ => (hdiag i).1)
  calc
    operatorTrace A = ∑ i, operatorTrace (term i) := hsum ▸ (htraceSum Finset.univ).2
    _ = ∑ i, ∫ x, kernelEntry B i i (x, x) ∂μ :=
      Finset.sum_congr rfl fun i _ => (hcyc i).2.2.symm.trans (hdiag i).2
    _ = ∫ x, operatorTrace (B (x, x)) ∂μ := by
      simp only [hfibre]
      exact (integral_finsetSum Finset.univ fun i _ => (hdiag i).1).symm

end Langlands.Analysis.OperatorIdeals
