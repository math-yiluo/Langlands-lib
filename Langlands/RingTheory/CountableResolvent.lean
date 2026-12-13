import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Resolvents in countable-dimensional algebras -/

noncomputable section

namespace Langlands

open Polynomial Finset Cardinal

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Left inverses of all nonzero scalar shifts, indexed by the units of the
coefficient field. -/
def HasLeftResolvents (K : Type*) [Field K] [Algebra K A] (x : A) : Prop :=
  ∀ c : Kˣ, ∃ z : A, z * (x - algebraMap K A c) = 1

/-- Clearing denominators by evaluation in a single noncommuting variable. -/
theorem linearIndependent_leftResolvents {x : A} (hx : Transcendental K x)
    (v : Kˣ → A) (hv : ∀ c : Kˣ, v c * (x - algebraMap K A c) = 1) :
    LinearIndependent K v := by
  classical
  refine linearIndependent_iff'.mpr fun s b hb i hi => ?_
  let q (j : Kˣ) := X - C (j : K)
  let P := ∑ j ∈ s, C (b j) * ∏ k ∈ s.erase j, q k
  have he (j : Kˣ) (hj : j ∈ s) :
      v j * aeval x (∏ k ∈ s, q k) = aeval x (∏ k ∈ s.erase j, q k) := by
    rw [← mul_prod_erase s q hj, map_mul, ← mul_assoc, show aeval x (q j) = x - algebraMap K A j by
      simp [q], hv, one_mul]
  have hz : P = 0 := by
    apply (transcendental_iff.mp hx)
    rw [← zero_mul (aeval x (∏ k ∈ s, q k)), ← hb, sum_mul]
    unfold P
    rw [map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [map_mul, aeval_C, smul_mul_assoc, he j hj, Algebra.smul_def]
  have H := congrArg (eval (i : K)) hz
  rw [eval_zero] at H
  unfold P at H
  rw [eval_finsetSum, sum_eq_single_of_mem i hi] at H
  · simp only [eval_mul, eval_C, eval_prod, q, eval_sub, eval_X] at H
    exact (mul_eq_zero.mp H).resolve_right (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun hij => (ne_of_mem_erase hj) (Units.ext hij.symm))
  · intro j hj hji
    rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hji.symm, hi⟩), mul_zero]
    simp [q]

variable [Uncountable K]

theorem HasLeftResolvents.isAlgebraic {x : A} (h : HasLeftResolvents K x)
    (hd : Module.rank K A ≤ ℵ₀) : IsAlgebraic K x := by
  by_contra ht
  choose v hv using h
  have hcard := (linearIndependent_leftResolvents (show Transcendental K x from ht) v hv).cardinal_lift_le_rank
  have hbound : Cardinal.lift.{_} (Cardinal.mk Kˣ) ≤ ℵ₀ := hcard.trans (by simpa using hd)
  have : Countable Kˣ := Cardinal.mk_le_aleph0_iff.mp (by simpa using hbound)
  have hs : Function.Surjective (fun z : Option Kˣ => z.elim 0 (fun u => (u : K))) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨none, ha.symm⟩
    · exact ⟨some (Units.mk0 a ha), rfl⟩
  exact not_countable (Function.Surjective.countable hs)

omit [Uncountable K] in
private theorem left_multiple_aeval_pow {x : A} (h : HasLeftResolvents K x)
    {f : K[X]} (hs : f.Splits) (hf : f ≠ 0) : ∃ (n : ℕ) (u : A), u * aeval x f = x ^ n := by
  induction hs using Submonoid.closure_induction with
  | mem f hmem =>
    obtain (⟨c, rfl⟩ | ⟨c, rfl⟩) := hmem
    · have hc : c ≠ 0 := by rintro rfl; simp at hf
      exact ⟨0, algebraMap K A c⁻¹, by rw [aeval_C, ← map_mul, inv_mul_cancel₀ hc, map_one, pow_zero]⟩
    · by_cases hc : c = 0
      · subst c; exact ⟨1, 1, by simp⟩
      · obtain ⟨z, hz⟩ := h (Units.mk0 (-c) (neg_ne_zero.mpr hc))
        exact ⟨0, z, by simpa using hz⟩
  | one => exact ⟨0, 1, by simp⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨m, u, hu⟩ := ihf (left_ne_zero_of_mul hf)
    obtain ⟨n, v, hv⟩ := ihg (right_ne_zero_of_mul hf)
    have he : x ^ m * aeval x g = aeval x g * x ^ m := by
      have := congrArg (aeval x) (mul_comm (X ^ m) g)
      simpa using this
    exact ⟨n + m, v * u, by rw [map_mul, mul_assoc v, ← mul_assoc u, hu, he,
      ← mul_assoc, hv, pow_add]⟩

variable [IsAlgClosed K]

/-- Over an uncountable algebraically closed field, if every nonzero scalar
shift of an element of a countable-dimensional algebra is left invertible,
the element is nilpotent. -/
theorem HasLeftResolvents.isNilpotent {x : A} (h : HasLeftResolvents K x)
    (hd : Module.rank K A ≤ ℵ₀) : IsNilpotent x := by
  obtain ⟨f, hf, he⟩ := h.isAlgebraic hd
  obtain ⟨n, u, hu⟩ := left_multiple_aeval_pow h (IsAlgClosed.splits f) hf
  exact ⟨n, by rw [← hu, he, mul_zero]⟩

/-- The Jacobson radical is nil under the same dimension and field hypotheses. -/
theorem isNilpotent_of_mem_jacobson (hd : Module.rank K A ≤ ℵ₀) {x : A}
    (hx : x ∈ Ring.jacobson A) : IsNilpotent x := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hx
  apply HasLeftResolvents.isNilpotent _ hd
  intro c
  obtain ⟨z, hz⟩ := hx (-algebraMap K A (↑c⁻¹ : K))
  rw [Ideal.mem_bot, sub_eq_zero] at hz
  refine ⟨z * -algebraMap K A (↑c⁻¹ : K), ?_⟩
  rw [mul_sub, mul_assoc z _ (algebraMap K A _), neg_mul, ← map_mul,
    Units.inv_mul, map_one, mul_neg z (1 : A), mul_one, sub_neg_eq_add, hz]

/-- Schur's lemma for countable-dimensional simple modules over an algebra
over an uncountable algebraically closed field. -/
theorem endomorphism_scalar_of_countable {V : Type*} [AddCommGroup V] [Module K V]
    [Module A V] [IsScalarTower K A V] [IsSimpleModule A V]
    (hd : Module.rank K V ≤ ℵ₀) (f : Module.End A V) :
    ∃ c : K, f = c • (1 : Module.End A V) := by
  classical
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let ev : Module.End A V →ₗ[K] V :=
    { toFun := fun g => g v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := by
    intro a b hab
    by_contra h
    have hz : (a - b) v = 0 := sub_eq_zero.mpr hab
    exact hv (LinearMap.injective_of_ne_zero (sub_ne_zero.mpr h) (hz.trans (map_zero _).symm))
  have hr : Module.rank K (Module.End A V) ≤ ℵ₀ := by
    have h := LinearMap.lift_rank_le_of_injective ev hev
    simpa using h.trans (by simpa using hd : Cardinal.lift.{_} (Module.rank K V) ≤ ℵ₀)
  by_contra! h
  have hres : HasLeftResolvents K f := by
    intro c
    refine ⟨(f - algebraMap K (Module.End A V) c)⁻¹, inv_mul_cancel₀ (sub_ne_zero.mpr ?_)⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact h _
  exact h 0 (by rw [zero_smul]; exact isNilpotent_iff_eq_zero.mp (hres.isNilpotent hr))

end Langlands
