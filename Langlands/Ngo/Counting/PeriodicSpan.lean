import WeilConjectures.ZetaSeries
import Mathlib.FieldTheory.Fixed
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Descent for locally periodic semilinear Frobenius -/

noncomputable section
set_option autoImplicit false

open FiniteField Function

namespace Langlands.Ngo.Counting

universe u v

variable (k : Type u) [Field k] [Finite k] {Ω : Type u} [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] {V : Type v} [AddCommGroup V] [Module Ω V] (T : V →+ V)

/-- Arithmetic Frobenius semilinearity together with a positive period
for each individual vector. -/
structure PeriodicFrobenius (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω]
    {V : Type v} [AddCommGroup V] [Module Ω V] (T : V →+ V) : Prop where
  semilinear (a : Ω) (v : V) : T (a • v) = a ^ Nat.card k • T v
  periodic (v : V) : ∃ n : ℕ, 0 < n ∧ T^[n] v = v

private theorem trace_fixed (v : V) (n : ℕ) (hv : T^[n] v = v) :
    T (∑ i : Fin n, T^[i.val] v) = ∑ i : Fin n, T^[i.val] v := by
  let f (i : ℕ) := T^[i] v
  have h : ∀ i, T (f i) = f (i + 1) := fun i => (iterate_succ_apply' T i v).symm
  rw [Fin.sum_univ_eq_sum_range f n, map_sum]
  simp_rw [h]
  have hsum := (Finset.sum_range_succ' f n).symm.trans (Finset.sum_range_succ f n)
  rw [show f n = f 0 from hv] at hsum
  exact add_right_cancel hsum

variable {T k}

omit [Algebra k Ω] [IsAlgClosed Ω] in
theorem PeriodicFrobenius.iterate_smul (h : PeriodicFrobenius k Ω T)
    (a : Ω) (v : V) (i : ℕ) : T^[i] (a • v) = a ^ (Nat.card k ^ i) • T^[i] v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', ih, h.semilinear, ← pow_mul, ← pow_succ, iterate_succ_apply']

/-- A functional killing the fixed vectors vanishes on a vector of period
equal to the degree of a given finite extension. -/
private theorem vanishes_of_period (h : PeriodicFrobenius k Ω T) (φ : V →ₗ[Ω] Ω)
    (hf : ∀ v, T v = v → φ v = 0) (v : V) (E : Type u) [Field E] [Algebra k E]
    [Finite E] [FiniteDimensional k E] (hv : T^[Module.finrank k E] v = v) : φ v = 0 := by
  let := Fintype.ofFinite k
  let := Fintype.ofFinite E
  let n := Module.finrank k E
  let j : E →ₐ[k] Ω := IsAlgClosed.lift
  let σ := frobeniusAlgEquivOfAlgebraic k E
  let ζ : Fin n → E →ₐ[k] Ω := fun i => j.comp (σ ^ i.val).toAlgHom
  have hinj : Injective ζ := by
    intro i l he
    apply (bijective_frobeniusAlgEquivOfAlgebraic_pow k E).injective
    ext x
    exact j.injective (AlgHom.congr_fun he x)
  have hact (a : E) (i : ℕ) : j ((σ ^ i) a) = j a ^ (Nat.card k ^ i) := by
    rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Fintype.card_eq_nat_card, map_pow]
  have htr (a : E) : T^[n] (j a • v) = j a • v := by
    have he : σ ^ n = 1 := by
      rw [show n = orderOf σ from (orderOf_frobeniusAlgEquivOfAlgebraic k E).symm,
        pow_orderOf_eq_one]
    rw [h.iterate_smul, ← hact, he, hv]
    rfl
  have hc (i : Fin n) (a : E) : φ (T^[i.val] v) * ζ i a = φ (T^[i.val] (j a • v)) := by
    rw [h.iterate_smul, map_smul, smul_eq_mul, mul_comm, ← hact]
    rfl
  have hli := (linearIndependent_toLinearMap k E Ω).comp ζ hinj
  have hz : ∀ i : Fin n, φ (T^[i.val] v) = 0 := by
    apply (Fintype.linearIndependent_iff.mp hli) (fun i => φ (T^[i.val] v))
    apply LinearMap.ext
    intro a
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply,
      AlgHom.toLinearMap_apply, smul_eq_mul, LinearMap.zero_apply, hc, ← map_sum]
    exact hf _ (trace_fixed T _ n (htr a))
  exact hz ⟨0, Module.finrank_pos⟩

/-- The fixed vectors span, including for spaces of infinite dimension. -/
theorem PeriodicFrobenius.span_fixed (h : PeriodicFrobenius k Ω T) :
    Submodule.span Ω {v : V | T v = v} = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hφ
  apply LinearMap.ext
  intro v
  obtain ⟨n, hn, hv⟩ := h.periodic v
  have : Finite (galoisExtension k n) := Module.finite_of_finite k
  exact vanishes_of_period h φ (fun w hw => hle (Submodule.subset_span hw)) v
    (galoisExtension k n) (by rw [finrank_galoisExtension k n hn.ne']; exact hv)

/-- Every nonzero stable subspace contains a nonzero fixed vector. -/
theorem PeriodicFrobenius.exists_nonzero_fixed (h : PeriodicFrobenius k Ω T)
    (W : Submodule Ω V) (hW : ∀ v ∈ W, T v ∈ W) (hne : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ T v = v := by
  let U : W →+ W := {
    toFun := fun v => ⟨T v, hW v v.property⟩
    map_zero' := Subtype.ext (map_zero T)
    map_add' := fun v w => Subtype.ext (map_add T v.val w.val) }
  have hi (n : ℕ) (v : W) : (U^[n] v).val = T^[n] v.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact congrArg T ih
  have hU : PeriodicFrobenius k Ω U := by
    refine ⟨fun a v => Subtype.ext (h.semilinear a v.val), fun v => ?_⟩
    obtain ⟨n, hn, hv⟩ := h.periodic v.val
    exact ⟨n, hn, Subtype.ext ((hi n v).trans hv)⟩
  by_contra! hz
  have hle : (⊤ : Submodule Ω W) ≤ ⊥ := by
    rw [← hU.span_fixed]
    apply Submodule.span_le.mpr
    intro w hw
    change w ∈ (⊥ : Submodule Ω W)
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hw'
    exact hz w w.property hw' (congrArg Subtype.val (show U w = w from hw))
  obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff W).mp hne
  have hv0 : (⟨v, hv⟩ : W) ∈ (⊥ : Submodule Ω W) := hle Submodule.mem_top
  rw [Submodule.mem_bot] at hv0
  exact hv' (congrArg Subtype.val hv0)

end Langlands.Ngo.Counting
