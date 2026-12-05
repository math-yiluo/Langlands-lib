import Langlands.Representation.Archimedean.ChevalleyEilenbergAlternating

/-! # The square of the Chevalley–Eilenberg differential -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {L : Type*} [LieRing L] [LieAlgebra R L]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- The alternating Chevalley–Eilenberg differential as a linear map in the cochain. -/
def chevalleyEilenbergD (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ) :
    (L [⋀^Fin q]→ₗ[R] V) →ₗ[R] (L [⋀^Fin (q + 1)]→ₗ[R] V) where
  toFun := chevalleyEilenbergAlternating π q
  map_add' f g := by
    ext x
    simp only [add_apply, chevalleyEilenbergAlternating_apply, map_add,
      Pi.add_apply]
  map_smul' c f := by
    ext x
    simp only [RingHom.id_apply, smul_apply, chevalleyEilenbergAlternating_apply,
      map_smul, Pi.smul_apply]

@[simp] theorem chevalleyEilenbergD_apply (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ)
    (f : L [⋀^Fin q]→ₗ[R] V) (x : Fin (q + 1) → L) :
    chevalleyEilenbergD π q f x = chevalleyEilenbergDifferential π q f x :=
  chevalleyEilenbergAlternating_apply π q f x

omit [Invertible (2 : R)] in
private def contract (q : ℕ) (u : L) :
    (L [⋀^Fin (q + 1)]→ₗ[R] V) →ₗ[R] (L [⋀^Fin q]→ₗ[R] V) where
  toFun f := f.curryLeft u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Invertible (2 : R)] in
private theorem contract_apply {q : ℕ} (u : L) (f : L [⋀^Fin (q + 1)]→ₗ[R] V)
    (x : Fin q → L) : contract q u f x = f (Fin.cons u x) := rfl

omit [Invertible (2 : R)] in
private theorem eq_of_contract_eq {q : ℕ} {f g : L [⋀^Fin (q + 1)]→ₗ[R] V}
    (h : ∀ u, contract q u f = contract q u g) : f = g := by
  ext x
  have hx := congrArg (fun c : L [⋀^Fin q]→ₗ[R] V => c (Fin.tail x)) (h (x 0))
  simpa only [contract_apply, Fin.cons_self_tail] using hx

private def lieDerivative (π : L →ₗ⁅R⁆ Module.End R V) (u : L) :
    (q : ℕ) → Module.End R (L [⋀^Fin q]→ₗ[R] V)
  | 0 =>
    { toFun f := (π u).compAlternatingMap f
      map_add' f g := by ext x; simp
      map_smul' c f := by ext x; simp }
  | q + 1 => (contract (q + 1) u).comp (chevalleyEilenbergD π (q + 1)) +
      (chevalleyEilenbergD π q).comp (contract q u)

private theorem lieDerivative_apply (π : L →ₗ⁅R⁆ Module.End R V) (u : L) (q : ℕ)
    (f : L [⋀^Fin q]→ₗ[R] V) (x : Fin q → L) :
    lieDerivative π u q f x = π u (f x) - ∑ j : Fin q, f (Function.update x j ⁅u, x j⁆) := by
  cases q with
  | zero => simp [lieDerivative]
  | succ q =>
    change contract (q + 1) u (chevalleyEilenbergD π (q + 1) f) x +
      chevalleyEilenbergD π q (contract q u f) x = _
    have h : ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        f (Fin.cons ⁅u, x j⁆ (Fin.removeNth j x)) = ∑ j, f (Function.update x j ⁅u, x j⁆) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth]
      rfl
    rw [contract_apply, chevalleyEilenbergD_apply, chevalleyEilenbergDifferential_cons,
      chevalleyEilenbergD_apply, chevalleyEilenbergDifferential_apply]
    simp only [contract_apply, smul_add, Finset.smul_sum, Finset.sum_add_distrib, ← h]
    abel

private theorem contract_lieDerivative (π : L →ₗ⁅R⁆ Module.End R V) (u v : L) (q : ℕ)
    (f : L [⋀^Fin (q + 1)]→ₗ[R] V) :
    contract q v (lieDerivative π u (q + 1) f) =
      lieDerivative π u q (contract q v f) - contract q ⁅u, v⁆ f := by
  ext x
  simp only [contract_apply, lieDerivative_apply, sub_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
  abel

private theorem lieDerivative_lie (π : L →ₗ⁅R⁆ Module.End R V) (u v : L) (q : ℕ)
    (f : L [⋀^Fin q]→ₗ[R] V) :
    lieDerivative π u q (lieDerivative π v q f) - lieDerivative π v q (lieDerivative π u q f) =
      lieDerivative π ⁅u, v⁆ q f := by
  induction q with
  | zero =>
    ext x
    simp [lieDerivative, LieHom.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_apply]
  | succ q ih =>
    apply eq_of_contract_eq
    intro x
    have hb : contract q ⁅⁅u, v⁆, x⁆ f =
        contract q ⁅u, ⁅v, x⁆⁆ f - contract q ⁅v, ⁅u, x⁆⁆ f := by
      change f.curryLeft ⁅⁅u, v⁆, x⁆ = f.curryLeft ⁅u, ⁅v, x⁆⁆ - f.curryLeft ⁅v, ⁅u, x⁆⁆
      rw [lie_lie, map_sub]
    simp only [map_sub, contract_lieDerivative, hb]
    rw [← ih (contract q x f)]
    abel

private theorem contract_d_zero (π : L →ₗ⁅R⁆ Module.End R V) (u : L)
    (f : L [⋀^Fin 0]→ₗ[R] V) :
    contract 0 u (chevalleyEilenbergD π 0 f) = lieDerivative π u 0 f := by
  ext x
  simp [contract_apply, chevalleyEilenbergDifferential_apply, lieDerivative]

private theorem contract_d_succ (π : L →ₗ⁅R⁆ Module.End R V) (u : L) (q : ℕ)
    (f : L [⋀^Fin (q + 1)]→ₗ[R] V) :
    contract (q + 1) u (chevalleyEilenbergD π (q + 1) f) =
      lieDerivative π u (q + 1) f - chevalleyEilenbergD π q (contract q u f) := by
  simp [lieDerivative]

private theorem lieDerivative_d (π : L →ₗ⁅R⁆ Module.End R V) (u : L) (q : ℕ)
    (f : L [⋀^Fin q]→ₗ[R] V) :
    lieDerivative π u (q + 1) (chevalleyEilenbergD π q f) =
      chevalleyEilenbergD π q (lieDerivative π u q f) := by
  induction q with
  | zero =>
    apply eq_of_contract_eq
    intro v
    simp only [contract_lieDerivative, contract_d_zero]
    rw [← lieDerivative_lie π u v 0 f]
    abel
  | succ q ih =>
    apply eq_of_contract_eq
    intro v
    simp only [contract_lieDerivative, contract_d_succ, map_sub, ih]
    rw [← lieDerivative_lie π u v (q + 1) f]
    abel

/-- Applying the alternating Chevalley–Eilenberg differential twice gives zero. -/
theorem chevalleyEilenbergD_square (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ)
    (f : L [⋀^Fin q]→ₗ[R] V) :
    chevalleyEilenbergD π (q + 1) (chevalleyEilenbergD π q f) = 0 := by
  induction q with
  | zero =>
    apply eq_of_contract_eq
    intro u
    simp only [map_zero, contract_d_succ, lieDerivative_d, contract_d_zero, sub_self]
  | succ q ih =>
    apply eq_of_contract_eq
    intro u
    simp only [map_zero, contract_d_succ, lieDerivative_d, map_sub, ih, sub_zero, sub_self]

/-- The alternating differential takes a relative cochain to a relative cochain. -/
theorem chevalleyEilenbergD_mem_relativeCochains (π : L →ₗ⁅R⁆ Module.End R V)
    (k : LieSubalgebra R L) {q : ℕ} {f : L [⋀^Fin q]→ₗ[R] V}
    (hf : f ∈ relativeCochains π k q) :
    chevalleyEilenbergD π q f ∈ relativeCochains π k (q + 1) := by
  have hc (u : L) (hu : u ∈ k) : contract q u (chevalleyEilenbergD π q f) = 0 := by
    have hlie : lieDerivative π u q f = 0 := by
      ext x
      rw [lieDerivative_apply, hf.2 u hu, sub_self, zero_apply]
    cases q with
    | zero => rw [contract_d_zero, hlie]
    | succ q =>
      have hi : contract q u f = 0 := by
        ext x
        rw [contract_apply, zero_apply]
        exact hf.1 (Fin.cons u x) 0 (by simpa using hu)
      rw [contract_d_succ, hlie, hi, map_zero, sub_zero]
  apply mem_relativeCochains_of_differential π k
  · intro x i hi
    rw [← Fin.insertNth_self_removeNth i x, AlternatingMap.map_insertNth]
    have h := congrArg (fun g : L [⋀^Fin q]→ₗ[R] V => g (Fin.removeNth i x)) (hc (x i) hi)
    simp only [contract_apply, zero_apply] at h
    change ((-1 : ℤ) ^ (i : ℕ)) • chevalleyEilenbergD π q f (Fin.cons (x i) (i.removeNth x)) = 0
    rw [h, smul_zero]
  · intro x _
    rw [← chevalleyEilenbergD_apply, chevalleyEilenbergD_square, zero_apply]

end Langlands.Archimedean
