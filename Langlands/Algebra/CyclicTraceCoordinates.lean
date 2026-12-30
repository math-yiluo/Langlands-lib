import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Trace in cyclic coordinates -/

noncomputable section
universe u
namespace Langlands.CentralDivision.CyclicTrace

variable {K L B : Type u} [Field K] [Field L] [Algebra K L]
  [Ring B] [Algebra K B] {d : ℕ} {σ : L ≃ₐ[K] L} {c : Kˣ}

/-- A cyclic presentation equipped with a cyclically invariant trace. -/
structure Model (B : Type u) [Ring B] [Algebra K B] (σ : L ≃ₐ[K] L) (d : ℕ) (c : Kˣ) where
  ι : L →ₐ[K] B
  j : B
  T : B →ₗ[K] K
  degree : Module.finrank K L = d
  period : orderOf σ = d
  twist : ∀ x : L, j * ι x = ι (σ x) * j
  param : j ^ d = algebraMap K B (c : K)
  cyclic : ∀ x y : B, T (x * y) = T (y * x)
  one : T 1 = d
  dim : Module.finrank K B = d * d

namespace Model
variable (A : Model B σ d c)

include A in
theorem pos [FiniteDimensional K L] : 0 < d := A.degree ▸ Module.finrank_pos

theorem twist_pow (i : ℕ) (x : L) : A.j ^ i * A.ι x = A.ι ((σ ^ i) x) * A.j ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' σ, AlgEquiv.mul_apply, pow_succ', mul_assoc, ih, ← mul_assoc,
      A.twist, mul_assoc]

theorem trace_param (x : L) : A.T (A.ι x * A.j ^ d) = (c : K) * A.T (A.ι x) := by
  rw [A.param, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem trace_aut [FiniteDimensional K L] [IsGalois K L] (τ : L ≃ₐ[K] L) (x : L) :
    A.T (A.ι (τ x)) = A.T (A.ι x) := by
  have htop : Subgroup.zpowers σ = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers σ)).mp
    rw [Nat.card_zpowers, A.period, IsGalois.card_aut_eq_finrank, A.degree]
  have hτ : τ ∈ Subgroup.zpowers σ := by rw [htop]; exact Subgroup.mem_top _
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hτ
  clear hτ
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' σ, AlgEquiv.mul_apply, ← ih]
    apply mul_left_cancel₀ c.ne_zero
    have h1 : A.j ^ d = A.j * A.j ^ (d-1) := by
      rw [← pow_succ', Nat.sub_add_cancel A.pos]
    have h2 : A.j ^ d = A.j ^ (d-1) * A.j := by
      rw [← pow_succ, Nat.sub_add_cancel A.pos]
    rw [← A.trace_param, ← A.trace_param, h1, ← mul_assoc, ← A.twist, mul_assoc A.j,
      A.cyclic A.j, mul_assoc, ← h2, ← h1]

theorem trace_coeff [FiniteDimensional K L] [IsGalois K L] [CharZero K] (x : L) :
    A.T (A.ι x) = Algebra.trace K L x := by
  have h := congrArg (fun y => A.T (A.ι y)) (trace_eq_sum_automorphisms (K := K) x)
  rw [A.ι.commutes, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, A.one,
    map_sum, map_sum] at h
  simp_rw [A.trace_aut] at h
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, A.degree, nsmul_eq_mul, mul_comm] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr A.pos.ne') h.symm

theorem trace_zero (i : ℕ) (hi : σ ^ i ≠ 1) (x : L) : A.T (A.ι x * A.j ^ i) = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : L, (σ ^ i) y ≠ y := by
    by_contra! h
    exact hi (AlgEquiv.ext h)
  let z := x / ((σ ^ i) y - y)
  have hz : x = z * (σ ^ i) y - y * z := by
    rw [mul_comm y, ← mul_sub, div_mul_cancel₀ x (sub_ne_zero.mpr hy)]
  rw [hz, map_sub, map_mul A.ι, map_mul A.ι, sub_mul, map_sub, mul_assoc, ← A.twist_pow,
    ← mul_assoc, A.cyclic _ (A.ι y), mul_assoc, sub_self]

theorem trace_vanish (n : ℕ) (hn : n ≠ 0) (hnd : n ≠ d) (h2 : n < 2 * d) (x : L) :
    A.T (A.ι x * A.j ^ n) = 0 := by
  apply A.trace_zero
  intro h
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [A.period] at hd
  exact hnd (Nat.eq_of_dvd_of_lt_two_mul hn hd h2)

/-- Sum of the monomials with prescribed left coefficients. -/
def assemble : (Fin d → L) →ₗ[K] B where
  toFun X := ∑ i, A.ι (X i) * A.j ^ i.val
  map_add' X Y := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' t X := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

variable [FiniteDimensional K L] [CharZero K]

theorem assemble_injective : Function.Injective A.assemble := by
  suffices ∀ X : Fin d → L, A.assemble X = 0 → X = 0 by
    intro X Y h
    exact sub_eq_zero.mp (this (X - Y) (by rw [map_sub, h, sub_self]))
  intro X h
  funext i
  change X i = 0
  by_contra hi
  let y := (X i)⁻¹
  have htest : A.T (A.ι y * A.assemble X * A.j ^ (d - i.val)) = 0 := by
    rw [h, mul_zero, zero_mul, map_zero]
  change A.T (A.ι y * (∑ k, A.ι (X k) * A.j ^ k.val) * A.j ^ (d - i.val)) = 0 at htest
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single i] at htest
  · rw [← mul_assoc (A.ι y), mul_assoc, ← pow_add, Nat.add_sub_of_le i.isLt.le,
      ← map_mul, A.trace_param, show y * X i = 1 from inv_mul_cancel₀ hi, map_one, A.one] at htest
    exact mul_ne_zero c.ne_zero (Nat.cast_ne_zero.mpr A.pos.ne') htest
  · intro k _ hki
    rw [← mul_assoc (A.ι y), mul_assoc, ← pow_add, ← map_mul]
    exact A.trace_vanish _ (by omega) (by omega) (by omega) _
  · simp

/-- Cyclic coordinates, with inverse given implicitly by the trace pairing. -/
def equiv [FiniteDimensional K B] : (Fin d → L) ≃ₗ[K] B :=
  LinearEquiv.ofInjectiveOfFinrankEq A.assemble A.assemble_injective (by
    rw [A.dim, Module.finrank_pi_fintype]
    simp [A.degree])

end Model

/-- The contribution of two cyclic monomials to the trace of their product. -/
def term (σ : L ≃ₐ[K] L) (c : Kˣ) (X : Fin d → L) (i k : Fin d) : K :=
  if i.val + k.val = 0 then Algebra.trace K L (X i * X k)
  else if i.val + k.val = d then (c : K) * Algebra.trace K L (X i * (σ ^ i.val) (X k))
  else 0

namespace Model
variable [FiniteDimensional K L] [IsGalois K L] [CharZero K] (A : Model B σ d c)

theorem trace_mul (X : Fin d → L) (i k : Fin d) :
    A.T (A.ι (X i) * A.j ^ i.val * (A.ι (X k) * A.j ^ k.val)) = term σ c X i k := by
  rw [mul_assoc, ← mul_assoc (A.j ^ _), A.twist_pow, mul_assoc (A.ι ((σ ^ _) _)),
    ← pow_add, ← mul_assoc, ← map_mul, term]
  split_ifs with h h
  · rw [h, pow_zero, mul_one, A.trace_coeff, show i.val = 0 by omega, pow_zero,
      AlgEquiv.one_apply]
  · rw [h, A.trace_param, A.trace_coeff]
  · exact A.trace_vanish _ (by omega) h (by omega) _

variable [FiniteDimensional K B]

theorem trace_equiv (X : Fin d → L) :
    A.T (A.equiv X) = Algebra.trace K L (X ⟨0, A.pos⟩) := by
  change A.T (∑ k, A.ι (X k) * A.j ^ k.val) = _
  rw [map_sum, Finset.sum_eq_single ⟨0, A.pos⟩]
  · rw [pow_zero, mul_one, A.trace_coeff]
  · intro k _ hk
    exact A.trace_vanish _ (fun h => hk (Fin.ext h)) (by omega) (by omega) _
  · simp

theorem trace_square (X : Fin d → L) :
    A.T (A.equiv X ^ 2) = ∑ i, ∑ k, term σ c X i k := by
  change A.T ((∑ i, A.ι (X i) * A.j ^ i.val) ^ 2) = _
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, A.trace_mul]

end Model
end Langlands.CentralDivision.CyclicTrace
