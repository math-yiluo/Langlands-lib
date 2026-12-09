import Langlands.Algebra.JacobsonMorozov
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality

/-!
# Cartan weights on the cokernel of an `sl₂` raising operator

The kernel filtration of a nilpotent raising operator supplies an explicit
split annihilating polynomial for the induced Cartan action on its cokernel.
-/

noncomputable section

open Module Polynomial

namespace Langlands.Algebra

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-- The product of `X + C (j : k)` for `j < n`. Its roots are simple in
characteristic zero. -/
def sl2NormalWeightPolynomial (k : Type*) [Field k] (n : ℕ) : k[X] :=
  ∏ j ∈ Finset.range n, (X + C (j : k))

/-- Commuting a Cartan operator to the right of a raising power shifts it by
twice the exponent. -/
theorem sl2Cartan_mul_raise_pow {A H : End k V}
    (hHA : H * A = A * H + (2 : k) • A) (n : ℕ) :
    H * A ^ n = A ^ n * (H + (2 * (n : k)) • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      H * A ^ (n + 1) = A * (H * A ^ n) + (2 : k) • (A * A ^ n) := by
        rw [pow_succ', ← mul_assoc, hHA, add_mul, mul_assoc A H, smul_mul_assoc]
      _ = A ^ (n + 1) * (H + (2 * ((n + 1 : ℕ) : k)) • 1) := by
        rw [ih, ← mul_assoc, ← pow_succ']
        simp only [mul_add, mul_smul_comm, mul_one, Nat.cast_succ]
        module

omit [CharZero k] in
/-- The raising image is preserved by the Cartan operator. -/
theorem sl2Cartan_raise_range_le_comap {A H : End k V}
    (hHA : H * A = A * H + (2 : k) • A) : A.range ≤ A.range.comap H := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(H + (2 : k) • 1) x, ?_⟩
  have heq : H * A = A * (H + (2 : k) • 1) := by
    rw [hHA, mul_add, mul_smul_comm, mul_one]
  exact (LinearMap.congr_fun heq x).symm

/-- Raising-kernel order `n` bounds the factors needed to send a vector
into the raising image. -/
theorem aeval_sl2NormalWeightPolynomial_mem_range {A B H : End k V}
    (hAB : A * B = B * A + H) (hHA : H * A = A * H + (2 : k) • A)
    {n : ℕ} {x : V} (hx : (A ^ n) x = 0) :
    aeval H (sl2NormalWeightPolynomial k n) x ∈ A.range := by
  have hcomm : H.comp A = A.comp (H + (2 : k) • 1) := by
    change H * A = A * (H + (2 : k) • 1)
    rw [hHA, mul_add, mul_smul_comm, mul_one]
  have hpoly (P : k[X]) : ∀ z ∈ A.range, aeval H P z ∈ A.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨aeval (H + (2 : k) • 1) P v,
      (LinearMap.congr_fun
        (Langlands.LinearAlgebra.aeval_intertwines A hcomm P) v).symm⟩
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ n ih =>
    have hshift :
        (H - (n : k) • 1) * A ^ n = A ^ n * (H + (n : k) • 1) := by
      rw [sub_mul, smul_mul_assoc, one_mul, sl2Cartan_mul_raise_pow hHA]
      simp only [mul_add, mul_smul_comm, mul_one]
      module
    have hrec : (A ^ n) (A (B x)) = ((n : k) + 1) • (A ^ n) (H x + (n : k) • x) := by
      have h := pow_succ_mul_eq_of_sl2_pair hAB hHA n
      rw [hshift] at h
      have h := LinearMap.congr_fun h x
      simp only [Module.End.mul_apply, hx, map_zero, zero_add, LinearMap.smul_apply,
        LinearMap.add_apply, Module.End.one_apply] at h
      simpa only [pow_succ A n, Module.End.mul_apply] using h
    let c : k := ((n : k) + 1)⁻¹
    let y := H x + (n : k) • x - c • A (B x)
    have hy : (A ^ n) y = 0 := by
      have hc : (n : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      dsimp only [y]
      rw [map_sub, map_smul, hrec, smul_smul]
      simp [c, inv_mul_cancel₀ hc]
    have hrem : c • A (B x) ∈ A.range :=
      A.range.smul_mem c ⟨B x, rfl⟩
    have hxy : H x + (n : k) • x = y + c • A (B x) :=
      (sub_add_cancel _ _).symm
    rw [sl2NormalWeightPolynomial, Finset.prod_range_succ, map_mul, Module.End.mul_apply,
      map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hxy, map_add]
    exact A.range.add_mem (ih hy) (hpoly _ _ hrem)

/-- The Cartan action induced on the cokernel of the raising operator. -/
def sl2NormalCartan {A H : End k V} (hHA : H * A = A * H + (2 : k) • A) :
    End k (V ⧸ A.range) :=
  A.range.mapQ A.range H (sl2Cartan_raise_range_le_comap hHA)

/-- A nilpotent raising operator gives the stated split annihilator on its
cokernel. -/
theorem aeval_sl2NormalCartan_eq_zero {A B H : End k V}
    (hAB : A * B = B * A + H) (hHA : H * A = A * H + (2 : k) • A)
    {n : ℕ} (hn : A ^ n = 0) :
    aeval (sl2NormalCartan hHA) (sl2NormalWeightPolynomial k n) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := A.range.mkQ_surjective z
  have hcomm : (sl2NormalCartan hHA).comp A.range.mkQ = A.range.mkQ.comp H := rfl
  have h := LinearMap.congr_fun
    (Langlands.LinearAlgebra.aeval_intertwines A.range.mkQ hcomm
      (sl2NormalWeightPolynomial k n)) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h, LinearMap.zero_apply]
  change Submodule.Quotient.mk (aeval H (sl2NormalWeightPolynomial k n) x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact aeval_sl2NormalWeightPolynomial_mem_range hAB hHA
    (by simp [hn] : (A ^ n) x = 0)

end Langlands.Algebra
