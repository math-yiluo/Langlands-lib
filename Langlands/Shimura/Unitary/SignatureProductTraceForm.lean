import Langlands.Shimura.Unitary.Domain
import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.Group.Pi.Units

/-! # The real trace form on a product of signature centralizers -/

noncomputable section

open Algebra
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura

variable {I : Type*} [Fintype I] {n : ℕ}

local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → M₀)

/-- The skew-adjoint part of a commutant. -/
def skewCommutant {B : Type*} [Ring B] [Algebra ℝ B]
    (s : AlgebraInvolution ℝ B) (g : B) : Submodule ℝ B where
  carrier := {X | s X = -X ∧ Commute X g}
  zero_mem' := ⟨by simp, Commute.zero_left g⟩
  add_mem' {X Y} hX hY := by
    change (s X = -X ∧ Commute X g) at hX
    change (s Y = -Y ∧ Commute Y g) at hY
    exact ⟨by rw [s.apply_add, hX.1, hY.1, neg_add], hX.2.add_left hY.2⟩
  smul_mem' a X hX := by
    change (s X = -X ∧ Commute X g) at hX
    exact ⟨by rw [s.apply_smul, hX.1, smul_neg], hX.2.smul_left a⟩

variable (r : I → ℕ)
local notation "s" => AlgebraInvolution.pi fun i => signatureAdjoint n (r i)

theorem mem_productSkewCommutant_iff (g X : M) :
    X ∈ skewCommutant s g ↔
      ∀ i, signatureAdjoint n (r i) (X i) = -(X i) ∧ Commute (X i) (g i) := by
  constructor
  · intro h i
    change s X = -X ∧ Commute X g at h
    exact ⟨congrFun h.1 i, congrFun h.2.eq i⟩
  · intro h
    exact ⟨funext (fun i => (h i).1), funext (fun i => (h i).2.eq)⟩

/-- The sum, over the matrix factors, of the real parts of the trace of a
product. -/
def productMatrixTraceForm : LinearMap.BilinForm ℝ M :=
  ∑ i : I,
    ((LinearMap.mul ℝ M₀).compr₂
      (Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ))).compl₁₂
      (LinearMap.proj i) (LinearMap.proj i)

theorem productMatrixTraceForm_apply (X Y : M) :
    productMatrixTraceForm X Y = ∑ i : I, (Matrix.trace (X i * Y i)).re := by
  simp only [productMatrixTraceForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  rfl

/-- Simultaneous conjugation in the matrix product preserves the form. -/
theorem productMatrixTraceForm_units_conj (u : Mˣ) (X Y : M) :
    productMatrixTraceForm ((u : M) * X * (u⁻¹ : Mˣ).val)
      ((u : M) * Y * (u⁻¹ : Mˣ).val) = productMatrixTraceForm X Y := by
  have h : ((u : M) * X * (u⁻¹ : Mˣ).val) * ((u : M) * Y * (u⁻¹ : Mˣ).val) =
      (u : M) * (X * Y) * (u⁻¹ : Mˣ).val := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [productMatrixTraceForm_apply, productMatrixTraceForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Matrix.trace ((((u : M) * X * (u⁻¹ : Mˣ).val) *
    ((u : M) * Y * (u⁻¹ : Mˣ).val)) i)).re = _
  rw [h]
  exact congrArg Complex.re (Matrix.trace_units_conj (MulEquiv.piUnits u i) (X i * Y i))

/-- It restricts to a nondegenerate real form on the skew-adjoint commutant
of a semisimple signature similitude. -/
theorem productMatrixTraceForm_nondegenerate_skewCommutant (g : Mˣ) (c : ℝˣ)
    (hs : ∀ i, Module.End.IsSemisimple ((g.val i).toLin'))
    (hg : g.val * s g.val = algebraMap ℝ M (c : ℝ)) :
    ((productMatrixTraceForm (I := I) (n := n)).restrict
      (skewCommutant s g.val)).Nondegenerate := by
  classical
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro X hX
  apply Subtype.ext
  funext i
  have hx := (mem_productSkewCommutant_iff r g.val X.val).mp X.property i
  refine eq_zero_of_re_trace_mul_signatureCentralizer (r i) (MulEquiv.piUnits g i) c
    (hs i) (congrFun hg i) (X.val i) hx.1 hx.2 ?_
  intro y hys hyc
  let Y : M := Function.update 0 i y
  have hY : Y ∈ skewCommutant s g.val := by
    apply (mem_productSkewCommutant_iff r _ _).mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Y, Function.update_self]
      exact ⟨hys, hyc⟩
    · simpa only [Y, Function.update_of_ne hj, Pi.zero_apply, map_zero, neg_zero] using
        And.intro (rfl : (0 : M₀) = 0) (Commute.zero_left (g.val j))
  have he := hX ⟨Y, hY⟩
  change productMatrixTraceForm X.val Y = 0 at he
  rw [productMatrixTraceForm_apply, Finset.sum_eq_single i] at he
  · simpa only [Y, Function.update_self] using he
  · intro j _ hj
    simp [Y, Function.update_of_ne hj]
  · simp

end Langlands.Shimura
