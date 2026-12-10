import Langlands.Representation.RealReductive.UnitaryLiePositiveDualCone

/-!
# Cone trace in matrix entries

The signature equation gives a signed sum of squared entries in each row.
Subtracting this sum from the ordinary row sum expresses the cone trace of a
conjugated torus angle in terms of entries joining opposite signs.
-/

open Matrix Langlands.Shimura
open scoped BigOperators

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

open private unitaryMatrices_inv from
  Langlands.Representation.RealReductive.UnitaryRegularOrbital

private theorem re_mul_real_mul_star (r : ℝ) (z : ℂ) :
    (z * (r : ℂ) * star z).re = r * ‖z‖ ^ 2 := by
  rw [Complex.star_def, mul_right_comm, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private theorem trace_re_conjTranspose_mul_real_diagonal (u : Mat) (d : Fin n → ℝ) :
    (trace (uᴴ * diagonal (fun a => (d a : ℂ)) * u)).re =
      ∑ a, ∑ b, d a * ‖u a b‖ ^ 2 := by
  rw [trace_mul_comm, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, ← mul_assoc, mul_right_comm]
  exact re_mul_real_mul_star _ _

omit [Fintype ι] in
private theorem unitaryMatrices_signed_row_norm_sq (g : G) (i : ι) (a : Fin n) :
    (∑ b : Fin n, (if b.val < p i then 1 else -1 : ℝ) *
      ‖unitaryMatrices ι n p g i a b‖ ^ 2) = if a.val < p i then 1 else -1 := by
  let u := unitaryMatrices ι n p g i
  let J := signatureMatrix n (p i)
  have hInv : unitaryMatrices ι n p g⁻¹ i = J * uᴴ * J :=
    congrFun (unitaryMatrices_inv g) i
  have hmul : u * unitaryMatrices ι n p g⁻¹ i = 1 := congrFun g.val.val_inv i
  have hu : u * J * uᴴ = J := by
    calc
      u * J * uᴴ = (u * J * uᴴ) * (J * J) := by
        rw [show J * J = 1 from signatureMatrix_sq n (p i), mul_one]
      _ = (u * (J * uᴴ * J)) * J := by noncomm_ring
      _ = J := by rw [← hInv, hmul, one_mul]
  have haa := congrArg (fun M : Mat => (M a a).re) hu
  change ((u * signatureMatrix n (p i) * uᴴ) a a).re =
    ((signatureMatrix n (p i)) a a).re at haa
  rw [signatureMatrix, diagonal_apply_eq, Matrix.mul_apply, Complex.re_sum] at haa
  simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at haa
  change (∑ b : Fin n, (if b.val < p i then 1 else -1 : ℝ) * ‖u a b‖ ^ 2) = _
  convert haa using 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b.val < p i <;> simpa [hb] using
      (re_mul_real_mul_star (if b.val < p i then 1 else -1) (u a b)).symm
  · split_ifs <;> simp

omit [Fintype ι] in
private theorem unitaryMatrices_row_norm_sq (g : G) (i : ι) (a : Fin n) :
    (∑ b : Fin n, ‖unitaryMatrices ι n p g i a b‖ ^ 2) =
      1 + 2 * ∑ b : Fin n, if (a.val < p i ↔ b.val < p i) then 0
        else ‖unitaryMatrices ι n p g i a b‖ ^ 2 := by
  let u := unitaryMatrices ι n p g i
  let s : Fin n → ℝ := fun b => if b.val < p i then 1 else -1
  have hrow : (∑ b, s b * ‖u a b‖ ^ 2) = s a :=
    unitaryMatrices_signed_row_norm_sq g i a
  have hs : s a * s a = 1 := by
    by_cases ha : a.val < p i <;> simp [s, ha]
  calc
    ∑ b, ‖u a b‖ ^ 2 = ∑ b, (s a * (s b * ‖u a b‖ ^ 2) +
        2 * (if (a.val < p i ↔ b.val < p i) then 0 else ‖u a b‖ ^ 2)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a.val < p i <;> by_cases hb : b.val < p i <;>
        simp [s, ha, hb] <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrow, hs]

/-- The cone trace of a conjugated torus angle is its diagonal value plus twice
the sum of signed row angles times squared entries joining opposite signs. -/
theorem unitaryLieConeTrace_conj_torusAngleMap (g : G) (θ : Angles) :
    unitaryLieConeTrace p (unitaryLieMatrixConjugation g (torusAngleMap ι n θ)) =
      ∑ i : ι, ((∑ a : Fin n, if a.val < p i then θ (i, a) else -θ (i, a)) +
        2 * ∑ a : Fin n, ∑ b : Fin n, if (a.val < p i ↔ b.val < p i) then 0
          else (if a.val < p i then θ (i, a) else -θ (i, a)) *
            ‖unitaryMatrices ι n p g i a b‖ ^ 2) := by
  rw [unitaryLieConeTrace_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unitaryLieHermitianCoordinate_conj, unitaryLieHermitianCoordinate_torusAngleMap,
    trace_re_conjTranspose_mul_real_diagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let d := if a.val < p i then θ (i, a) else -θ (i, a)
  let u := unitaryMatrices ι n p g i
  change (∑ b, d * ‖u a b‖ ^ 2) = d + 2 * ∑ b,
    if (a.val < p i ↔ b.val < p i) then 0 else d * ‖u a b‖ ^ 2
  have hterm (b : Fin n) :
      (if (a.val < p i ↔ b.val < p i) then 0 else d * ‖u a b‖ ^ 2) =
        d * (if (a.val < p i ↔ b.val < p i) then 0 else ‖u a b‖ ^ 2) := by
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.mul_sum, unitaryMatrices_row_norm_sq g i a]
  ring

/-- For Hermitian representatives only the positive-to-negative block is needed.
Each squared entry has coefficient twice the corresponding angle difference. -/
theorem unitaryLieConeTrace_conj_torusAngleMap_of_isHermitian (g : G) (θ : Angles)
    (hg : ∀ i, (unitaryMatrices ι n p g i).IsHermitian) :
    unitaryLieConeTrace p (unitaryLieMatrixConjugation g (torusAngleMap ι n θ)) =
      ∑ i : ι, ((∑ a : Fin n, if a.val < p i then θ (i, a) else -θ (i, a)) +
        2 * ∑ a : Fin n, ∑ b : Fin n, if a.val < p i ∧ p i ≤ b.val then
          (θ (i, a) - θ (i, b)) * ‖unitaryMatrices ι n p g i a b‖ ^ 2 else 0) := by
  rw [unitaryLieConeTrace_conj_torusAngleMap]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun x : ℝ => _ + 2 * x) ?_
  set u := unitaryMatrices ι n p g i
  let pos := fun a b : Fin n => if a.val < p i ∧ ¬ b.val < p i then
    θ (i, a) * ‖u a b‖ ^ 2 else 0
  let neg := fun a b : Fin n => if a.val < p i ∧ ¬ b.val < p i then
    -θ (i, b) * ‖u a b‖ ^ 2 else 0
  have hnorm (a b : Fin n) : ‖u b a‖ = ‖u a b‖ := by
    have h : star (u b a) = u a b := (hg i).apply a b
    rw [← h, Complex.star_def, Complex.norm_conj]
  have hsplit (a b : Fin n) :
      (if (a.val < p i ↔ b.val < p i) then 0
        else (if a.val < p i then θ (i, a) else -θ (i, a)) * ‖u a b‖ ^ 2) =
        pos a b + neg b a := by
    by_cases ha : a.val < p i <;> by_cases hb : b.val < p i <;>
      simp only [pos, neg, ha, hb, hnorm b a, iff_true, iff_false, not_true,
        not_false_eq_true, true_and, false_and, ite_true, ite_false, zero_add, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [show (∑ a, ∑ b, neg b a) = (∑ a, ∑ b, neg a b) from Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a.val < p i ∧ p i ≤ b.val <;>
    simp [pos, neg, hab, sub_eq_add_neg, add_mul]

/-- The quadratic contribution of a rectangular block to the cone trace.
The row and column angles belong to the positive and negative indices,
respectively. -/
noncomputable def unitaryLieBoostQuadratic {α β : Type*} [Fintype α] [Fintype β]
    (θpos : α → ℝ) (θneg : β → ℝ) (B : Matrix α β ℂ) : ℝ :=
  2 * ∑ a, ∑ b, (θpos a - θneg b) * ‖B a b‖ ^ 2

theorem unitaryLieConeTrace_conj_torusAngleMap_eq_boostQuadratic (g : G) (θ : Angles)
    (hg : ∀ i, (unitaryMatrices ι n p g i).IsHermitian) :
    unitaryLieConeTrace p (unitaryLieMatrixConjugation g (torusAngleMap ι n θ)) =
      ∑ i : ι, ((∑ a : Fin n, if a.val < p i then θ (i, a) else -θ (i, a)) +
        unitaryLieBoostQuadratic
          (fun a : {a : Fin n // a.val < p i} => θ (i, a.val))
          (fun b : {b : Fin n // p i ≤ b.val} => θ (i, b.val))
          ((unitaryMatrices ι n p g i).submatrix Subtype.val Subtype.val)) := by
  rw [unitaryLieConeTrace_conj_torusAngleMap_of_isHermitian g θ hg]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun x : ℝ => _ + 2 * x) ?_
  let F : Fin n → Fin n → ℝ :=
    fun a b => (θ (i, a) - θ (i, b)) * ‖unitaryMatrices ι n p g i a b‖ ^ 2
  change (∑ a : Fin n, ∑ b : Fin n, if a.val < p i ∧ p i ≤ b.val then F a b else 0) =
    ∑ a : {a : Fin n // a.val < p i}, ∑ b : {b : Fin n // p i ≤ b.val}, F a.val b.val
  rw [← Finset.sum_subtype (Finset.univ.filter fun a : Fin n => a.val < p i)
    (by simp) (fun a => ∑ b : {b : Fin n // p i ≤ b.val}, F a b.val),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a.val < p i
  · simp only [ha, true_and, ite_true]
    rw [← Finset.sum_subtype (Finset.univ.filter fun b : Fin n => p i ≤ b.val)
      (by simp) (F a), Finset.sum_filter]
  · simp [ha]

end Langlands.RealReductive
