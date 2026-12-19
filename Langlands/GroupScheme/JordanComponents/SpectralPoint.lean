import Langlands.GroupScheme.JordanComponents.ExponentialPolynomial
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-! # The matrix of exponential polynomials attached to an invertible matrix -/

noncomputable section

universe u v

open Polynomial

set_option autoImplicit false

namespace Langlands.GroupScheme.JordanComponents

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- A polynomial vanishing at every eigenvalue of a semisimple matrix over an algebraically
closed field annihilates the matrix. -/
theorem aeval_eq_zero_of_isSemisimple [IsAlgClosed K] {S : Matrix ι ι K}
    (hS : Module.End.IsSemisimple (Matrix.toLin' S)) {q : K[X]}
    (hq : ∀ μ : K, Module.End.HasEigenvalue (Matrix.toLin' S) μ → q.eval μ = 0) : aeval S q = 0 := by
  have h : aeval (Matrix.toLin' S) q = 0 := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ μ : K, Module.End.eigenspace (Matrix.toLin' S) μ := by
      rw [hS.iSup_eigenspace_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x => aeval (Matrix.toLin' S) q x = 0)
      hv (fun μ x hx => ?_) (by simp) (fun x y hx hy => by simp [hx, hy])
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hev : Module.End.HasEigenvector (Matrix.toLin' S) μ x := ⟨hx, hx0⟩
      rw [Module.End.aeval_apply_of_hasEigenvector hev,
        hq μ (Module.End.hasEigenvalue_of_hasEigenvector hev), zero_smul]
  apply (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K)).injective
  rw [← aeval_algHom_apply, map_zero]
  exact h

/-- The eigenvalues of an invertible matrix lie in a finite set of units. -/
theorem exists_finset_units_eigenvalues {S : Matrix ι ι K} (hS : IsUnit S) :
    ∃ Λ : Finset Kˣ, ∀ μ : K, Module.End.HasEigenvalue (Matrix.toLin' S) μ → ∃ w ∈ Λ, (w : K) = μ := by
  classical
  refine ⟨(minpoly K (Matrix.toLin' S)).roots.toFinset.preimage Units.val
    Units.val_injective.injOn, fun μ hμ => ?_⟩
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have h0 := hμ.mem_spectrum
    rw [spectrum.zero_mem_iff] at h0
    exact h0 (hS.map (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K)))
  refine ⟨Units.mk0 μ hμ0, ?_, rfl⟩
  rw [Finset.mem_preimage, Multiset.mem_toFinset, Units.val_mk0,
    mem_roots (minpoly.ne_zero_of_finite K _)]
  exact Module.End.hasEigenvalue_iff_isRoot.1 hμ

section Spectral

variable [DecidableEq Kˣ] (S : Matrix ι ι K) (Λ : Finset Kˣ)

/-- The spectral idempotent of `S` at `w`: the Lagrange basis polynomial of the nodes `Λ` at
`w`, evaluated at `S`. -/
def spectralIdempotent (w : Kˣ) : Matrix ι ι K :=
  aeval S (Lagrange.basis Λ (fun v : Kˣ => (v : K)) w)

/-- The matrix `∑ w ∈ Λ, c w • E_w` over a `K`-algebra `B`, where `E_w` are the spectral
idempotents of `S`. -/
def spectralSum (B : Type*) [CommRing B] [Algebra K B] (c : Kˣ → B) : Matrix ι ι B :=
  ∑ w ∈ Λ, c w • (algebraMap K B).mapMatrix (spectralIdempotent S Λ w)

variable {S Λ}

theorem eval_lagrangeBasis {w v : Kˣ} (hw : w ∈ Λ) (hv : v ∈ Λ) :
    (Lagrange.basis Λ (fun x : Kˣ => (x : K)) w).eval (v : K) = if w = v then 1 else 0 := by
  split_ifs with hwv
  · subst hwv
    exact Lagrange.eval_basis_self (Units.val_injective.injOn) hw
  · exact Lagrange.eval_basis_of_ne hwv hv

variable (hΛ : ∀ q : K[X], (∀ w ∈ Λ, q.eval (w : K) = 0) → aeval S q = 0)
include hΛ

theorem sum_spectralIdempotent : ∑ w ∈ Λ, spectralIdempotent S Λ w = 1 := by
  have h := hΛ (∑ w ∈ Λ, Lagrange.basis Λ (fun x : Kˣ => (x : K)) w - 1) fun v hv => by
    simp only [eval_sub, eval_finsetSum, eval_one]
    rw [Finset.sum_congr rfl (fun w hw => eval_lagrangeBasis hw hv)]
    simp [hv]
  rwa [map_sub, map_sum, map_one, sub_eq_zero] at h

theorem spectralIdempotent_mul {w v : Kˣ} (hw : w ∈ Λ) (hv : v ∈ Λ) :
    spectralIdempotent S Λ w * spectralIdempotent S Λ v =
      if w = v then spectralIdempotent S Λ w else 0 := by
  have h := hΛ (Lagrange.basis Λ (fun x : Kˣ => (x : K)) w *
      Lagrange.basis Λ (fun x : Kˣ => (x : K)) v -
      if w = v then Lagrange.basis Λ (fun x : Kˣ => (x : K)) w else 0) fun x hx => by
    by_cases hwv : w = v
    · subst hwv
      simp only [↓reduceIte, eval_sub, eval_mul, eval_lagrangeBasis hw hx]
      split_ifs <;> simp
    · simp only [hwv, ↓reduceIte, eval_sub, eval_mul, eval_lagrangeBasis hw hx,
        eval_lagrangeBasis hv hx, eval_zero]
      split_ifs with h1 h2 <;> simp_all
  rw [map_sub, map_mul, apply_ite (aeval S), map_zero, sub_eq_zero] at h
  exact h

theorem sum_pow_smul_spectralIdempotent (a : ℕ) :
    ∑ w ∈ Λ, ((w : K) ^ a) • spectralIdempotent S Λ w = S ^ a := by
  have h := hΛ (X ^ a - ∑ w ∈ Λ, C ((w : K) ^ a) * Lagrange.basis Λ (fun x : Kˣ => (x : K)) w)
    fun v hv => by
      simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
      rw [Finset.sum_congr rfl (fun w hw => by rw [eval_lagrangeBasis hw hv])]
      simp [hv]
  rw [map_sub, map_pow, aeval_X, map_sum, sub_eq_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

theorem spectralSum_mul (B : Type*) [CommRing B] [Algebra K B] (c c' : Kˣ → B) :
    spectralSum S Λ B c * spectralSum S Λ B c' = spectralSum S Λ B (c * c') := by
  simp only [spectralSum, Finset.sum_mul_sum, smul_mul_smul_comm, ← map_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_congr rfl fun v hv => by rw [spectralIdempotent_mul hΛ hw hv]]
  simp only [apply_ite, map_zero, smul_zero, Finset.sum_ite_eq, hw, ↓reduceIte, Pi.mul_apply]

theorem spectralSum_one (B : Type*) [CommRing B] [Algebra K B] :
    spectralSum S Λ B 1 = 1 := by
  simp only [spectralSum, Pi.one_apply, one_smul, ← map_sum, sum_spectralIdempotent hΛ, map_one]

omit hΛ in
theorem map_spectralSum {B B' : Type*} [CommRing B] [Algebra K B] [CommRing B'] [Algebra K B']
    (f : B →ₐ[K] B') (c : Kˣ → B) :
    f.mapMatrix (spectralSum S Λ B c) = spectralSum S Λ B' (fun w => f (c w)) := by
  ext i j
  simp [spectralSum, Matrix.sum_apply, Matrix.smul_apply]

theorem spectralSum_pow (a : ℕ) :
    spectralSum S Λ K (fun w => (w : K) ^ a) = S ^ a := by
  rw [← sum_pow_smul_spectralIdempotent hΛ a]
  simp [spectralSum]

end Spectral

/-- **Additive Jordan decomposition** of a square matrix over a perfect field: `M = N + S`
with `N` nilpotent, `S` semisimple and `N`, `S` commuting. -/
theorem exists_isNilpotent_add_isSemisimple [PerfectField K] (M : Matrix ι ι K) :
    ∃ N S : Matrix ι ι K, M = N + S ∧ Commute N S ∧ IsNilpotent N ∧
      Module.End.IsSemisimple (Matrix.toLin' S) := by
  obtain ⟨e, he⟩ : ∃ e : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K),
      ∀ A, e A = Matrix.toLin' A := ⟨Matrix.toLinAlgEquiv', fun _ => rfl⟩
  obtain ⟨n, hn, s, hs, hnil, hss, hf⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := e M)
  have hcomm : Commute n s :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hs (Algebra.commute_of_mem_adjoin_self hn).symm
  refine ⟨e.symm n, e.symm s, ?_, hcomm.map e.symm, hnil.map e.symm, ?_⟩
  · apply e.injective
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
    exact hf
  · rw [← he, e.apply_symm_apply]
    exact hss

/-- **Multiplicative Jordan decomposition** of an invertible matrix over a perfect field:
`M = S * U` with `S` invertible and semisimple, `U` unipotent, and `S`, `U` commuting. -/
theorem exists_semisimple_mul_unipotent [PerfectField K] (M : Matrix ι ι K)
    (hM : IsUnit M) :
    ∃ S U : Matrix ι ι K, S * U = M ∧ Commute S U ∧ IsUnit S ∧
      Module.End.IsSemisimple (Matrix.toLin' S) ∧ IsNilpotent (U - 1) := by
  obtain ⟨N, S, hMNS, hNS, hNnil, hSss⟩ := exists_isNilpotent_add_isSemisimple M
  have hSM : Commute S M := by
    rw [hMNS]
    exact hNS.symm.add_right (Commute.refl S)
  have hSunit : IsUnit S := by
    have hNM : Commute (-N) M := by
      rw [hMNS]
      exact ((Commute.refl N).add_right hNS).neg_left
    have h := hNnil.neg.isUnit_add_left_of_commute hM hNM
    rwa [hMNS, add_neg_cancel_comm] at h
  obtain ⟨Su, rfl⟩ := hSunit
  refine ⟨Su, (↑(Su⁻¹) : Matrix ι ι K) * M, Units.mul_inv_cancel_left Su M,
    (Commute.refl _).units_inv_right.mul_right hSM, Su.isUnit, hSss, ?_⟩
  have hU : (↑(Su⁻¹) : Matrix ι ι K) * M - 1 = (↑(Su⁻¹) : Matrix ι ι K) * N := by
    rw [hMNS, mul_add, Units.inv_mul, add_sub_cancel_right]
  rw [hU]
  exact Commute.isNilpotent_mul_left hNS.symm.units_inv_left hNnil

/-- **The exponential-polynomial matrix of an invertible matrix.** Over an algebraically
closed field of characteristic zero, an invertible matrix `M = S * U` (multiplicative Jordan
decomposition) admits an invertible matrix `Φ` of exponential polynomials whose value at
`(a, n)` is `S ^ a * U ^ n` for all natural numbers `a` and `n`. -/
theorem exists_expPoly_matrix [IsAlgClosed K] [CharZero K] (M : Matrix ι ι K)
    (hM : IsUnit M) :
    ∃ (S U : Matrix ι ι K) (Φ : Matrix ι ι (ExpPolyAlgebra K)),
      S * U = M ∧ Commute S U ∧ IsNilpotent (U - 1) ∧ IsUnit Φ ∧
        ∀ a n : ℕ, (expEval K a n).mapMatrix Φ = S ^ a * U ^ n := by
  classical
  obtain ⟨S, U, hSU, hcomm, hS, hSss, hU⟩ := exists_semisimple_mul_unipotent M hM
  obtain ⟨Λ, hΛev⟩ := exists_finset_units_eigenvalues hS
  have hΛ : ∀ q : K[X], (∀ w ∈ Λ, q.eval (w : K) = 0) → aeval S q = 0 := fun q hq =>
    aeval_eq_zero_of_isSemisimple hSss fun μ hμ => by
      obtain ⟨w, hw, rfl⟩ := hΛev μ hμ
      exact hq w hw
  obtain ⟨d, hd⟩ := hU
  let A := ExpPolyAlgebra K
  let ΦS : Matrix ι ι A := spectralSum S Λ A fun w => MonoidAlgebra.single w 1
  let ΨS : Matrix ι ι A := spectralSum S Λ A fun w => MonoidAlgebra.single w⁻¹ 1
  have hΦΨ : ΦS * ΨS = 1 := by
    rw [spectralSum_mul hΛ, ← spectralSum_one hΛ A]
    congr 1
    funext w
    rw [Pi.mul_apply, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]
    rfl
  have hΦS : IsUnit ΦS := ⟨⟨ΦS, ΨS, hΦΨ, mul_eq_one_comm.1 hΦΨ⟩, rfl⟩
  let x : Matrix ι ι A := (algebraMap K A).mapMatrix (U - 1)
  have hx : x ^ d = 0 := by
    simp only [x, ← map_pow, hd, map_zero]
  let Θ : Matrix ι ι A := UnipotentMatrix.binomialPower K d x (MonoidAlgebra.single 1 X)
  have hd' : (U - 1) ^ (d + 1) = 0 := by rw [pow_succ, hd, zero_mul]
  have hx' : x ^ (d + 1) = 0 := by rw [pow_succ, hx, zero_mul]
  refine ⟨S, U, ΦS * Θ, hSU, hcomm, ⟨d, hd⟩,
    hΦS.mul (UnipotentMatrix.isUnit_binomialPower K d x hx' _), fun a n => ?_⟩
  rw [map_mul, map_spectralSum, UnipotentMatrix.map_binomialPower]
  have hxmap : (expEval K a n).mapMatrix x = U - 1 := by
    ext i j
    simp only [x, AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact (expEval K a n).commutes _
  rw [hxmap, expEval_single, eval_X, Units.val_one, one_pow, mul_one,
    UnipotentMatrix.binomialPower_natCast K d (U - 1) hd' n, add_sub_cancel,
    ← spectralSum_pow hΛ a]
  congr 2
  funext w
  simp

/-- The unipotent part as a polynomial family: for a unipotent matrix `U` and a positive
integer `e`, there is an invertible polynomial matrix whose value at each natural number `k`
is `U ^ (e * k)` and whose value at `1 / e` is `U`. -/
theorem exists_polynomial_unipotent_family [CharZero K] (U : Matrix ι ι K)
    (hU : IsNilpotent (U - 1)) (e : ℕ) (he : 0 < e) :
    ∃ Ψ : Matrix ι ι K[X], IsUnit Ψ ∧
      (∀ k : ℕ, (aeval (k : K)).mapMatrix Ψ = U ^ (e * k)) ∧
        (aeval ((e : K)⁻¹)).mapMatrix Ψ = U := by
  obtain ⟨d, hd⟩ := hU
  have hd' : (U - 1) ^ (d + 1) = 0 := by rw [pow_succ, hd, zero_mul]
  let x : Matrix ι ι K[X] := (algebraMap K K[X]).mapMatrix (U - 1)
  have hx' : x ^ (d + 1) = 0 := by simp only [x, ← map_pow, hd', map_zero]
  have hmap (r : K) : (aeval r).mapMatrix x = U - 1 := by
    ext i j
    simp [x]
  have heval (r : K) : (aeval r).mapMatrix
      (UnipotentMatrix.binomialPower K d x (C (e : K) * X)) =
      UnipotentMatrix.binomialPower K d (U - 1) ((e : K) * r) := by
    rw [UnipotentMatrix.map_binomialPower, hmap]
    simp
  refine ⟨UnipotentMatrix.binomialPower K d x (C (e : K) * X),
    UnipotentMatrix.isUnit_binomialPower K d x hx' _, fun k => ?_, ?_⟩
  · rw [heval, ← Nat.cast_mul, UnipotentMatrix.binomialPower_natCast K d (U - 1) hd',
      add_sub_cancel]
  · have he' : (e : K) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
    have h1 := UnipotentMatrix.binomialPower_natCast K d (U - 1) hd' 1
    rw [Nat.cast_one] at h1
    rw [heval, mul_inv_cancel₀ he', h1, add_sub_cancel, pow_one]

end Langlands.GroupScheme.JordanComponents
