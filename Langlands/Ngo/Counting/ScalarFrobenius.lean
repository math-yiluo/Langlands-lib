import Langlands.Ngo.Counting.PeriodicSpan
import WeilConjectures.Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Arithmetic Frobenius on a scalar extension -/

noncomputable section
set_option autoImplicit false

open FiniteField Function TensorProduct

namespace Langlands.Ngo.Counting

universe u v

variable (k : Type u) [Field k] [Fintype k] (Ω : Type u) [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (A : Type v) [CommRing A] [Algebra k A]

/-- Arithmetic Frobenius acting on the scalar factor. -/
def scalarFrob : (Ω ⊗[k] A) ≃ₐ[k] (Ω ⊗[k] A) :=
  Algebra.TensorProduct.congr (frobeniusAlgEquivOfAlgebraic k Ω) (.refl : A ≃ₐ[k] A)

variable {Ω A}

@[simp] theorem scalarFrob_tmul (a : Ω) (x : A) :
    scalarFrob k Ω A (a ⊗ₜ[k] x) = (a ^ Fintype.card k) ⊗ₜ[k] x := rfl

/-- Every scalar has a positive period under arithmetic Frobenius. -/
theorem exists_scalar_period (a : Ω) : ∃ n : ℕ, 0 < n ∧ a ^ (Fintype.card k ^ n) = a := by
  let E := IntermediateField.adjoin k ({a} : Set Ω)
  have : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := k) a)
  have : Finite E := Module.finite_of_finite k
  let := Fintype.ofFinite E
  refine ⟨Module.finrank k E, Module.finrank_pos, ?_⟩
  rw [← Module.card_eq_pow_finrank]
  exact (pow_card_eq_self_iff_mem_range (algebraMap E Ω)).mpr
    ⟨⟨a, IntermediateField.mem_adjoin_simple_self k a⟩, rfl⟩

theorem scalarFrob_pow_tmul (a : Ω) (x : A) (n : ℕ) :
    (scalarFrob k Ω A ^ n) (a ⊗ₜ[k] x) = (a ^ (Fintype.card k ^ n)) ⊗ₜ[k] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, scalarFrob_tmul, ← pow_mul, ← pow_succ]

variable (Ω A)

theorem periodic_scalarFrob : PeriodicFrobenius k Ω (scalarFrob k Ω A).toAlgHom.toRingHom.toAddMonoidHom := by
  constructor
  · intro a x
    change scalarFrob k Ω A (a • x) = _ • scalarFrob k Ω A x
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, Nat.card_eq_fintype_card]
    exact congrArg (· * scalarFrob k Ω A x) (scalarFrob_tmul k a (1 : A))
  · intro x
    change ∃ n : ℕ, 0 < n ∧ (⇑(scalarFrob k Ω A))^[n] x = x
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      obtain ⟨n, hn, ha⟩ := exists_scalar_period k a
      exact ⟨n, hn, by rw [← AlgEquiv.coe_pow, scalarFrob_pow_tmul, ha]⟩
    | add x y hx hy =>
      obtain ⟨m, hm, hx⟩ := hx
      obtain ⟨n, hn, hy⟩ := hy
      refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
      rw [← AlgEquiv.coe_pow, map_add, AlgEquiv.coe_pow]
      exact congrArg₂ (· + ·) ((show IsPeriodicPt (scalarFrob k Ω A) m x from hx).mul_const n)
        ((show IsPeriodicPt (scalarFrob k Ω A) n y from hy).const_mul m)

variable {Ω A}

/-- Fixed tensors are precisely those defined over the ground field. -/
theorem scalarFrob_fixed_iff (x : Ω ⊗[k] A) : scalarFrob k Ω A x = x ↔
    ∃ y : A, (1 : Ω) ⊗ₜ[k] y = x := by
  let σ := (frobeniusAlgEquivOfAlgebraic k Ω).toLinearEquiv.toLinearMap
  have he : Exact (Algebra.linearMap k Ω) (σ - (LinearMap.id : Ω →ₗ[k] Ω)) := by
    intro a
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact pow_card_eq_self_iff_mem_range (algebraMap k Ω)
  constructor
  · intro hx
    have h0 : (σ - (LinearMap.id : Ω →ₗ[k] Ω)).rTensor A x = 0 := by
      rw [LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.sub_apply,
        LinearMap.id_apply, sub_eq_zero]
      exact hx
    obtain ⟨z, rfl⟩ := (Module.Flat.rTensor_exact A he x).mp h0
    clear h0 hx
    induction z using TensorProduct.inductionOn with
    | tmul a y =>
      refine ⟨a • y, ?_⟩
      rw [LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add u v hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, by rw [tmul_add, ha, hb, map_add]⟩
  · rintro ⟨y, rfl⟩
    rw [scalarFrob_tmul, one_pow]

/-- A nonzero stable ideal meets the original algebra nontrivially. -/
theorem exists_tmul_mem_of_stable [IsAlgClosed Ω] (I : Ideal (Ω ⊗[k] A)) (hne : I ≠ ⊥)
    (hs : ∀ x ∈ I, scalarFrob k Ω A x ∈ I) :
    ∃ y : A, y ≠ 0 ∧ (1 : Ω) ⊗ₜ[k] y ∈ I := by
  have hn : I.restrictScalars Ω ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).mp hne
    exact (Submodule.ne_bot_iff _).mpr ⟨x, hx, hx0⟩
  obtain ⟨x, hx, hx0, hf⟩ := (periodic_scalarFrob k Ω A).exists_nonzero_fixed _ hs hn
  obtain ⟨y, rfl⟩ := (scalarFrob_fixed_iff k x).mp hf
  exact ⟨y, fun hy => hx0 (by rw [hy, tmul_zero]), hx⟩

end Langlands.Ngo.Counting
