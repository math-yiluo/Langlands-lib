import Langlands.Algebra.ProductFieldModuleTrace
import Langlands.Global.AdelicFunctoriality.Trace

/-!
# Ranks of the summands of a representation with rational trace
-/

noncomputable section

open scoped TensorProduct
open Module

namespace Langlands.Algebra

section TraceRepresentative

variable {b K : Type*} [Field b] [Field K] [Algebra b K] [FiniteDimensional b K]
  [_root_.Algebra.IsSeparable b K]

/-- The representative of a linear functional under the nondegenerate field trace form. -/
def traceRepresentative (t : K →ₗ[b] b) : K :=
  ((_root_.Algebra.traceForm b K).toDual (_root_.traceForm_nondegenerate b K)).symm t

theorem traceRepresentative_apply (t : K →ₗ[b] b) (x : K) :
    _root_.Algebra.trace b K (traceRepresentative t * x) = t x :=
  congrArg (fun f : Module.Dual b K => f x)
    (((_root_.Algebra.traceForm b K).toDual
      (_root_.traceForm_nondegenerate b K)).apply_symm_apply t)

end TraceRepresentative

open Langlands.Global.AdelicFunctoriality

variable {b k K : Type*} [Field b] [Field k] [Field K] [CharZero b] [CharZero k]
  [Algebra b k] [Algebra b K] [FiniteDimensional b K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Algebra k (F i)] [∀ i, FiniteDimensional k (F i)] [∀ i, Algebra K (F i)]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- If the trace on the original field is defined over the common base, each
central-idempotent summand has the same dimension over its own coefficient field. -/
theorem productFieldSummandDim_eq_of_rationalTrace
    (e : (k ⊗[b] K) ≃ₐ[k] ∀ i, F i)
    (he : ∀ (a : K) i, e ((1 : k) ⊗ₜ[b] a) i = algebraMap K (F i) a)
    (ρ : (∀ i, F i) →ₐ[k] Module.End k V)
    (t : K →ₗ[b] b)
    (ht : ∀ a : K, LinearMap.trace k V (ρ (e ((1 : k) ⊗ₜ[b] a))) = algebraMap b k (t a))
    (d : ℕ) (hd : finrank k V = finrank b K * d) (i : ι) :
    productFieldSummandDim ρ i = d := by
  let c := traceRepresentative t
  let A := (k ⊗[b] K)
  let X := (∀ j, F j)
  let f : A →ₗ[k] k := (LinearMap.trace k V).comp (ρ.toLinearMap.comp e.toLinearMap)
  let g : A →ₗ[k] k :=
    (_root_.Algebra.trace k X).comp
      (e.toLinearMap.comp (LinearMap.mulLeft k ((1 : k) ⊗ₜ[b] c : A)))
  have hfg : f = g := by
    apply LinearMap.restrictScalars_injective b
    apply TensorProduct.ext'
    intro r a
    change f (r ⊗ₜ[b] a) = g (r ⊗ₜ[b] a)
    have hr : r ⊗ₜ[b] a = r • ((1 : k) ⊗ₜ[b] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul]
    apply congrArg (r • ·)
    change LinearMap.trace k V (ρ (e ((1 : k) ⊗ₜ[b] a))) =
      _root_.Algebra.trace k X (e (((1 : k) ⊗ₜ[b] c) * ((1 : k) ⊗ₜ[b] a)))
    rw [ht, ← traceRepresentative_apply t a, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, trace_pi]
    exact (trace_tensor_pi F e (c * a)).symm
  have hcomp (x : F i) :
      _root_.Algebra.trace k (F i) (algebraMap K (F i) c * x) =
        (productFieldSummandDim ρ i : k) * _root_.Algebra.trace k (F i) x := by
    have h := LinearMap.congr_fun hfg (e.symm (Pi.single i x))
    change LinearMap.trace k V (ρ (e (e.symm (Pi.single i x)))) =
      _root_.Algebra.trace k X (e (((1 : k) ⊗ₜ[b] c) * e.symm (Pi.single i x))) at h
    rw [map_mul, e.apply_symm_apply, trace_productFieldSingle,
      ← Pi.single_mul_right, he, trace_pi] at h
    rw [Finset.sum_eq_single i, Pi.single_eq_same] at h
    · exact h.symm
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero]
    · simp
  have hrep : algebraMap K (F i) c = (productFieldSummandDim ρ i : F i) := by
    apply sub_eq_zero.mp
    apply (_root_.traceForm_nondegenerate k (F i)).1
    intro x
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, _root_.Algebra.traceForm_apply,
      _root_.Algebra.traceForm_apply, ← map_natCast (algebraMap k (F i)),
      ← Algebra.smul_def (productFieldSummandDim ρ i : k) x,
      map_smul, smul_eq_mul]
    exact hcomp x
  have hc : c = (productFieldSummandDim ρ i : K) :=
    (algebraMap K (F i)).injective (by simpa only [map_natCast] using hrep)
  have hdim : (finrank k V : k) = (finrank b K : k) * (productFieldSummandDim ρ i : k) := by
    calc
      (finrank k V : k) = algebraMap b k (t 1) := by
        simpa only [← Algebra.TensorProduct.one_def, map_one, LinearMap.trace_one] using ht 1
      _ = _ := by
        rw [← traceRepresentative_apply t 1, mul_one]
        change algebraMap b k (_root_.Algebra.trace b K c) = _
        rw [hc, ← map_natCast (algebraMap b K), _root_.Algebra.trace_algebraMap,
          nsmul_eq_mul, map_mul, map_natCast, map_natCast]
  rw [hd, Nat.cast_mul] at hdim
  have hpos : (finrank b K : k) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  exact_mod_cast (mul_left_cancel₀ hpos hdim).symm

end Langlands.Algebra
