import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries

/-! # Entries of the adjoint in the antidiagonal similitude model -/

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- In the antidiagonal coordinates the adjoint is the conjugate transpose about the
antidiagonal. -/
theorem adjoint_entry (A : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.adjoint A w i j = C.unitary.c w (A (C.unitary.bar w) j.rev i.rev) := by
  let J := C.unitary.form w
  have hJ (a b : Fin n) : J.val a b = if a.rev = b then 1 else 0 := C.standardForm w a b
  have hleft (X : Matrix (Fin n) (Fin n) (C.unitary.B w)) (a b : Fin n) :
      (J.val * X) a b = X a.rev b := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single a.rev]
    · rw [hJ, ite_eq_left rfl, one_mul]
    · intro k hk
      rw [hJ, ite_eq_right (Ne.symm hk), zero_mul]
  have hright (X : Matrix (Fin n) (Fin n) (C.unitary.B w)) (a b : Fin n) :
      (X * J.val) a b = X a b.rev := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single b.rev]
    · rw [hJ, Fin.rev_rev, ite_eq_left rfl, mul_one]
    · intro k hk
      have hkb : k.rev ≠ b := fun he => hk (by rw [← he, Fin.rev_rev])
      rw [hJ, ite_eq_right hkb, mul_zero]
  have hsq : J * J = 1 := by
    apply Units.ext
    ext a b
    change (J.val * J.val) a b = (1 : Matrix _ _ (C.unitary.B w)) a b
    rw [hleft, hJ, Fin.rev_rev, Matrix.one_apply]
  have hinv : (J⁻¹).val = J.val := by
    have he : J⁻¹ = J := by
      calc
        J⁻¹ = J⁻¹ * (J * J) := by rw [hsq, mul_one]
        _ = J := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg Units.val he
  change ((J.val * C.unitary.conjugateTranspose A w) * (J⁻¹).val) i j = _
  rw [hinv, hright, hleft, C.unitary.conjugateTranspose_apply]

end Langlands.BaseChange.Unitary.SimilitudeModel
