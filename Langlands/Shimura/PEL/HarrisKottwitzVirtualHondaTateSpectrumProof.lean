import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSpectrum

/-! # Specializing annihilators of a matrix twist -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open Polynomial Matrix

private theorem row_aeval {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) (z : ℂ)
    (x : Fin m → ℂ) (hx : x ᵥ* T = z • x) (f : ℚ[X]) :
    x ᵥ* (aeval T f) = (aeval z f) • x := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, vecMul_smul, vecMul_one,
      algebraMap_smul]
  | add f g hf hg => rw [map_add, vecMul_add, hf, hg, map_add, add_smul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, ← vecMul_vecMul, h, smul_vecMul, aeval_X, hx,
      map_mul (aeval z) _ X, aeval_X, mul_smul]

/-- Evaluate entries of a polynomial matrix in both the endomorphism algebra
and the complex numbers, then apply the given row eigenvector. -/
theorem virtualTwistSpectrum (B : Type) [Ring B] [Algebra ℚ B] (b : B)
    (m : ℕ) (T : Matrix (Fin m) (Fin m) ℚ) (α β : ℂ) :
    VirtualTwistSpectrumStatement B b m T α β := by
  rintro hα ⟨x, hx, he⟩ f hf
  let P : Matrix (Fin m) (Fin m) ℚ[X] := Matrix.of fun i j => C (T i j) * X
  have hb : (aeval b).mapMatrix (aeval P f) = 0 := by
    rw [← aeval_algHom_apply]
    have heq : (aeval b).mapMatrix P = Matrix.of fun i j => T i j • b := by
      ext i j
      change aeval b (C (T i j) * X) = T i j • b
      rw [map_mul, aeval_C, aeval_X, Algebra.smul_def]
    rw [heq, hf]
  let U := (aeval α).mapMatrix P
  have hu : aeval U f = 0 := by
    unfold U
    rw [aeval_algHom_apply]
    ext i j
    have hb' : aeval b ((aeval P f) i j) = 0 := congrArg (fun M => M i j) hb
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ b hb') hα
  have hx' : x ᵥ* U = (α * β) • x := by
    funext j
    change (∑ i, x i * aeval α (C (T i j) * X)) = α * β * x j
    rw [mul_assoc, ← he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, aeval_C, aeval_X]
    change x i * ((T i j : ℂ) * α) = _
    ring
  have h := row_aeval U (α * β) x hx' f
  rw [hu, vecMul_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hx

end Langlands.Shimura.PEL.KottwitzPointCount
