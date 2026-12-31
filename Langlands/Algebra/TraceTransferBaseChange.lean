import Langlands.Algebra.CentralSimpleTraceFunctional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Scalar transfer through a splitting isomorphism -/

noncomputable section
open scoped TensorProduct
open Module
namespace Langlands.CentralSimple
universe u
variable {K E D V L : Type u} [Field K] [Field E] [CharZero E] [Algebra K E] [FiniteDimensional K E]
  [DivisionRing D] [Algebra E D] [FiniteDimensional E D] [Algebra.IsCentral E D]
  [Algebra K D] [IsScalarTower K E D] [Field L] [Algebra K L]

omit [CharZero E] in
private theorem trace_one_degree : reducedTraceLinear E D 1 = (reducedDegree E D : E) := by
  let e := finiteGaloisSplittingChart E D
  apply (algebraMap E (finiteGaloisSplittingField E D)).injective
  rw [algebraMap_reducedTraceLinear E D e, ← Algebra.TensorProduct.one_def,
    map_one, Matrix.trace_one, Fintype.card_fin, map_natCast]

/-- A cyclic functional with values in a vector space takes on every element
its value on the normalized reduced trace embedded in the center. -/
theorem cyclic_eq_on_normalized_trace {W : Type u} [AddCommGroup W] [Module K W]
    (f : D →ₗ[K] W) (hf : ∀ x y : D, f (x * y) = f (y * x)) (x : D) :
    f x = f (algebraMap E D (reducedTraceLinear E D x / (reducedDegree E D : E))) := by
  let : CharZero K := ⟨fun m n h => Nat.cast_injective (R := E)
    (by simpa only [map_natCast] using congrArg (algebraMap K E) h)⟩
  have hd : (reducedDegree E D : E) ≠ 0 := Nat.cast_ne_zero.mpr (reducedDegree_pos E D).ne'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro p
  rw [map_sub, sub_eq_zero]
  have hp (a b : D) : (p.comp f) (a * b) = (p.comp f) (b * a) := congrArg p (hf a b)
  change (p.comp f) x = (p.comp f) _
  rw [eq_trace_mul_reducedTrace K E D _ hp x, eq_trace_mul_reducedTrace K E D _ hp,
    Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, trace_one_degree, div_mul_cancel₀ _ hd]

namespace TraceTransfer

variable {A : Type u} [Ring A] [Algebra K A]

/-- Extension of a scalar-valued functional to the new coefficient field. -/
def extend (L : Type u) [Field L] [Algebra K L] (f : A →ₗ[K] K) : L ⊗[K] A →ₗ[L] L :=
  (TensorProduct.AlgebraTensorModule.rid K L L).toLinearMap ∘ₗ f.baseChange L

private theorem extend_tmul (f : A →ₗ[K] K) (t : L) (x : A) :
    extend L f (t ⊗ₜ[K] x) = f x • t := by simp [extend]

private theorem extend_cyclic (f : A →ₗ[K] K) (hf : ∀ a b, f (a * b) = f (b * a))
    (x y : L ⊗[K] A) : extend L f (x * y) = extend L f (y * x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hx' => rw [add_mul, mul_add, map_add, map_add, hx, hx']
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hy hy' => rw [add_mul, mul_add, map_add, map_add, hy, hy']
    | tmul t b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        extend_tmul, extend_tmul, hf, mul_comm s t]

/-- A pairing obtained by multiplication followed by a linear functional has
the same description on extending scalars. -/
theorem extend_pairing {S : Type u} [AddCommGroup S] [Module K S]
    (B : LinearMap.BilinForm K S) (i : S →ₗ[K] A) (f : A →ₗ[K] K)
    (h : ∀ x y, B x y = f (i x * i y)) (z w : L ⊗[K] S) :
    B.baseChange L z w = extend L f (i.baseChange L z * i.baseChange L w) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hz hz' =>
    rw [map_add, LinearMap.add_apply, map_add, add_mul, map_add, hz, hz']
  | tmul a x =>
    induction w using TensorProduct.inductionOn with
    | add _ _ hw hw' => rw [map_add, map_add (i.baseChange L), mul_add, map_add, hw, hw']
    | tmul b y =>
      rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, extend_tmul, h]

variable [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module K V] [IsScalarTower K E V]

/-- A splitting identification over an extension of the ground field that
preserves the center carries transferred trace to transferred reduced trace. -/
theorem extend_trace (hd : finrank E V = reducedDegree E D)
    (e : L ⊗[K] D ≃ₐ[L] L ⊗[K] End E V)
    (hc : ∀ a : E, e (1 ⊗ₜ[K] algebraMap E D a) = 1 ⊗ₜ[K] algebraMap E (End E V) a)
    (l : E →ₗ[K] K) (x : D) :
    extend L (l.comp ((LinearMap.trace E V).restrictScalars K)) (e (1 ⊗ₜ[K] x)) =
      algebraMap K L (l (reducedTraceLinear E D x)) := by
  let f := l.comp ((LinearMap.trace E V).restrictScalars K)
  let g := ((extend L f).comp e.toLinearMap).restrictScalars K ∘ₗ TensorProduct.mk K L D 1
  have hg (a : D) : g a = extend L f (e (1 ⊗ₜ[K] a)) := rfl
  have hf (a b : End E V) : f (a * b) = f (b * a) := congrArg l (LinearMap.trace_mul_comm E a b)
  have hcyc (a b : D) : g (a * b) = g (b * a) := by
    rw [hg, hg, ← one_mul (1 : L), ← Algebra.TensorProduct.tmul_mul_tmul,
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul e, map_mul e, extend_cyclic f hf]
  have h := cyclic_eq_on_normalized_trace (E := E) g hcyc x
  have hn : (reducedDegree E D : E) ≠ 0 := Nat.cast_ne_zero.mpr (reducedDegree_pos E D).ne'
  rw [hg, hg, hc, extend_tmul, Algebra.smul_def, mul_one] at h
  refine h.trans ?_
  change algebraMap K L (l (LinearMap.trace E V (algebraMap E (End E V) _))) = _
  apply congrArg (algebraMap K L)
  apply congrArg l
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, hd, smul_eq_mul,
    div_mul_cancel₀ _ hn]

end TraceTransfer
end Langlands.CentralSimple
