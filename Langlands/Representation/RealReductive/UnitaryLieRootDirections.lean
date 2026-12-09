import Langlands.Representation.RealReductive.UnitaryLieOrbitalCommDeriv
import Mathlib.Data.Matrix.Basis

/-!
# Root-plane directions in the signature-skew algebra

The real and imaginary root-plane directions have the same value of the
quadratic trace form. Their commutator is diagonal, and commutation by a Cartan
element rotates the plane with coefficient equal to the angle gap.
-/

open Function Langlands.Shimura Matrix
open scoped BigOperators Classical Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The product of the two signature signs of a root plane. -/
def unitaryLieRootSign (r : ℕ) (a b : Fin n) : ℝ :=
  (if a.val < r then 1 else -1) * (if b.val < r then 1 else -1)

theorem unitaryLieRootSign_sq (r : ℕ) (a b : Fin n) :
    unitaryLieRootSign r a b ^ 2 = 1 := by
  unfold unitaryLieRootSign
  split_ifs <;> norm_num

private theorem ofReal_unitaryLieRootSign (r : ℕ) (a b : Fin n) :
    (unitaryLieRootSign r a b : ℂ) =
      (if a.val < r then 1 else -1) * (if b.val < r then 1 else -1) := by
  unfold unitaryLieRootSign
  split_ifs <;> norm_num

/-- The selected single-entry matrix minus its signature adjoint.
For distinct indices its entries are `z` and the signed reverse
entry. For equal indices the diagonal entry is `z - star z`. -/
def unitaryLieRootDirection (p : ι → ℕ) (i : ι) (a b : Fin n) (z : ℂ) : A :=
  let U : A := Pi.single i (Matrix.single a b z)
  U - productUnitaryInvolution ι n p U

omit [Fintype ι] in
theorem unitaryLieRootDirection_skew (i : ι) (a b : Fin n) (z : ℂ) :
    productUnitaryInvolution ι n p (unitaryLieRootDirection p i a b z) =
      -unitaryLieRootDirection p i a b z := by
  let σ := productUnitaryInvolution ι n p
  let U : A := Pi.single i (Matrix.single a b z)
  change σ.linear (U - σ U) = -(U - σ U)
  rw [map_sub]
  exact (congrArg (σ U - ·) (σ.apply_apply U)).trans (neg_sub _ _).symm

private theorem signatureAdjoint_single (r : ℕ) (a b : Fin n) (z : ℂ) :
    signatureAdjoint n r (Matrix.single a b z) =
      Matrix.single b a ((unitaryLieRootSign r a b : ℂ) * star z) := by
  ext k l
  rw [ComplexMatrix.signatureAdjoint_entry]
  by_cases hk : b = k
  · subst k
    by_cases hl : a = l
    · subst l
      rw [Matrix.single_apply_same, Matrix.single_apply_same, ofReal_unitaryLieRootSign]
      ring
    · simp [hl]
  · simp [hk]

omit [Fintype ι] in
theorem unitaryLieRootDirection_eq_single (i : ι) (a b : Fin n) (z : ℂ) :
    unitaryLieRootDirection p i a b z = Pi.single i
      (Matrix.single a b z - Matrix.single b a ((unitaryLieRootSign (p i) a b : ℂ) * star z)) := by
  funext j
  let U : A := Pi.single i (Matrix.single a b z)
  change U j - signatureAdjoint n (p j) (U j) = _
  by_cases h : j = i
  · subst j
    simp only [U, Pi.single_eq_same, signatureAdjoint_single]
  · have hU : U j = 0 := Pi.single_eq_of_ne h _
    rw [hU, (signatureAdjoint n (p j)).apply_zero, sub_zero, Pi.single_eq_of_ne h]

private theorem matrix_single_mul (a b c d : Fin n) (z w : ℂ) :
    Matrix.single a b z * Matrix.single c d w =
      if b = c then Matrix.single a d (z * w) else (0 : Mat) := by
  ext k l
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · by_cases h : b = c
    · subst c
      simp only [Matrix.single_apply]
      split_ifs <;> simp_all
    · simp [Matrix.single_apply, h, Ne.symm h]
  · intro j _ hj
    have he : Matrix.single a b z k j = 0 :=
      Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hj h.2.symm)
    rw [he, zero_mul]
  · simp

private theorem diagonal_mul_single (d : Fin n → ℂ) (a b : Fin n) (z : ℂ) :
    diagonal d * Matrix.single a b z = Matrix.single a b (d a * z) := by
  ext k l
  rw [diagonal_mul]
  have h : a = k ∧ b = l ∨ ¬ (a = k ∧ b = l) := em _
  rcases h with ⟨rfl, rfl⟩ | h
  · simp
  · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]

private theorem single_mul_diagonal (d : Fin n → ℂ) (a b : Fin n) (z : ℂ) :
    Matrix.single a b z * diagonal d = Matrix.single a b (z * d b) := by
  ext k l
  rw [mul_diagonal]
  have h : a = k ∧ b = l ∨ ¬ (a = k ∧ b = l) := em _
  rcases h with ⟨rfl, rfl⟩ | h
  · simp
  · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]

theorem unitaryLieCommutator_rootDirection_torusAngleMap (θ : Angles)
    (i : ι) (a b : Fin n) (z : ℂ) :
    unitaryLieCommutator (unitaryLieRootDirection p i a b z) (torusAngleMap ι n θ) =
      unitaryLieRootDirection p i a b (((θ (i, a) - θ (i, b) : ℝ) : ℂ) * Complex.I * z) := by
  let δ : ℂ := (θ (i, a) - θ (i, b) : ℝ)
  have hδ : star (δ * Complex.I * z) = -(δ * Complex.I) * star z := by
    simp only [δ, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  funext j
  change torusAngleMap ι n θ j * unitaryLieRootDirection p i a b z j -
    unitaryLieRootDirection p i a b z j * torusAngleMap ι n θ j =
      unitaryLieRootDirection p i a b (δ * Complex.I * z) j
  rw [unitaryLieRootDirection_eq_single, unitaryLieRootDirection_eq_single]
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same, torusAngleMap_apply, mul_sub, sub_mul, diagonal_mul_single,
      single_mul_diagonal, hδ]
    ext k l
    simp only [Matrix.sub_apply, Matrix.single_apply]
    dsimp only [δ]
    push_cast
    split_ifs <;> ring
  · simp [Pi.single_eq_of_ne hj]

omit [Fintype ι] in
theorem unitaryLieRootDirection_smul_real (i : ι) (a b : Fin n) (t : ℝ) (z : ℂ) :
    unitaryLieRootDirection p i a b (t • z) = t • unitaryLieRootDirection p i a b z := by
  rw [unitaryLieRootDirection_eq_single, unitaryLieRootDirection_eq_single]
  ext j k l
  by_cases hj : j = i
  · subst j
    simp only [Pi.smul_apply, Matrix.smul_apply, Pi.single_eq_same, Matrix.sub_apply,
      Matrix.single_apply, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
    split_ifs <;> ring
  · simp [Pi.single_eq_of_ne hj]

/-- The bracket of the real and imaginary root-plane directions is a
diagonal root vector multiplied by twice the signature sign. -/
theorem unitaryLieCommutator_rootDirection_imag_real (i : ι) {a b : Fin n} (hab : a ≠ b) :
    unitaryLieCommutator (unitaryLieRootDirection p i a b Complex.I)
        (unitaryLieRootDirection p i a b 1) =
      (2 * unitaryLieRootSign (p i) a b) • torusAngleMap ι n
        (Pi.single (i, a) 1 - Pi.single (i, b) 1) := by
  funext j
  change unitaryLieRootDirection p i a b 1 j * unitaryLieRootDirection p i a b Complex.I j -
      unitaryLieRootDirection p i a b Complex.I j * unitaryLieRootDirection p i a b 1 j =
    (2 * unitaryLieRootSign (p i) a b) • torusAngleMap ι n
      (Pi.single (i, a) 1 - Pi.single (i, b) 1) j
  simp only [unitaryLieRootDirection_eq_single, star_one, mul_one, Complex.star_def, Complex.conj_I,
    torusAngleMap_apply, Pi.sub_apply]
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same, mul_sub, sub_mul, matrix_single_mul, hab, Ne.symm hab, ite_false,
      ite_true, zero_sub, mul_one]
    ext k l
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst l
      by_cases hka : k = a
      · subst k
        simp [hab, Ne.symm hab]
        ring
      · by_cases hkb : k = b
        · subst k
          simp [hab, Ne.symm hab]
          ring
        · simp [hka, hkb, Ne.symm hka, Ne.symm hkb]
    · have hka : ¬ (a = k ∧ a = l) := fun h => hkl (h.1.symm.trans h.2)
      have hkb : ¬ (b = k ∧ b = l) := fun h => hkl (h.1.symm.trans h.2)
      simp [hka, hkb, hkl]
  · have hz (c k : Fin n) : (Pi.single (i, c) 1 : Angles) (j, k) = 0 :=
      Pi.single_eq_of_ne (fun h => hj (congrArg Prod.fst h)) _
    simp [Pi.single_eq_of_ne hj, hz]

omit [Fintype ι] in
/-- The value of the real trace form on a root-plane direction. -/
theorem trace_unitaryLieRootDirection_mul_self (i : ι) {a b : Fin n} (hab : a ≠ b) (z : ℂ) :
    let X := unitaryLieRootDirection p i a b z i
    (Matrix.trace (X * X)).re = -2 * unitaryLieRootSign (p i) a b * Complex.normSq z := by
  simp only [unitaryLieRootDirection_eq_single, Pi.single_eq_same, mul_sub, sub_mul, matrix_single_mul,
    hab, Ne.symm hab, ite_false, ite_true, Matrix.trace_sub, Matrix.trace_zero,
    Matrix.trace_single_eq_same, Complex.sub_re, Complex.star_def, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply, Complex.zero_re]
  ring

end

end Langlands.RealReductive
