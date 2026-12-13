import Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransfer
import Langlands.Shimura.Unitary.HarrisRankTwoWeylDiscriminant
import Mathlib.Tactic.Module
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RankTwoPower

variable {F : Type} [Field F]
local notation "Mat" => Matrix (Fin 2) (Fin 2) F
local notation "M(" a "," d ")" => (!![a, 1; d, a] : Mat)

private theorem expansion (a d : F) (n : ℕ) :
    ∃ A B : F, ∀ Y : Mat, Y ^ 2 = d • (1 : Mat) →
      (a • (1 : Mat) + Y) ^ n = A • (1 : Mat) + B • Y := by
  induction n with
  | zero => exact ⟨1, 0, fun Y _ => by simp⟩
  | succ n ih =>
    obtain ⟨A,B,h⟩ := ih
    refine ⟨A*a + B*d, A + B*a, fun Y hY => ?_⟩
    rw [pow_succ, h Y hY, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, one_mul, one_mul, mul_one, ← sq, hY]
    module

private theorem traceless_sq [CharZero F] (X : Mat) :
    (X - (X.trace / 2) • (1 : Mat)) ^ 2 = ((X.trace / 2)^2 - X.det) • (1 : Mat) := by
  ext i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
    Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem pow_affine [CharZero F] (X : Mat) (n : ℕ) (a d : F)
    (ha : X.trace / 2 = a) (hd : a^2 - X.det = d) :
    X ^ n = (M(a,d) ^ n) 0 0 • (1 : Mat) +
      (M(a,d) ^ n) 0 1 • (X - a • (1 : Mat)) := by
  let Y : Mat := !![0, 1; d, 0]
  have hY : Y^2 = d • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hM : M(a,d) = a • (1 : Mat) + Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  obtain ⟨A,B,h⟩ := expansion a d n
  have hX := traceless_sq X
  rw [ha, hd] at hX
  have h' := h _ hX
  rw [add_sub_cancel] at h'
  rw [hM, h Y hY, h']
  simp [Y]

theorem slope_zero_disc (a : F) (n : ℕ) :
    (M(a,0) ^ (n + 1)) 0 1 = ((n: F)+1)*a^n := by
  have h (k : ℕ) : (M(a,0) ^ k) 0 0 = a ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1), Matrix.mul_apply, Fin.sum_univ_two, ih, h]
    simp [pow_succ]
    ring

theorem slope_zero_trace (d : F) {n : ℕ} (he : Even n) :
    (M(0,d) ^ n) 0 1 = 0 := by
  have h : M(0,d) ^ 2 = d • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, pow_mul, h, _root_.smul_pow]
  simp

private theorem discr_affine (X : Mat) (a A B : F) :
    let Y := A • (1 : Mat) + B • (X - a • (1 : Mat))
    4 * Y.det - Y.trace ^ 2 = B ^ 2 * (4 * X.det - X.trace ^ 2) := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

variable [CharZero F]

theorem pow_eq (x : GeneralLinear 2 F) (n : ℕ) {p : F × F} (hp : kpRankTwoParameters x = p) :
    (x ^ n).val = (M(p.1,p.2) ^ n) 0 0 • (1 : Mat) +
      kpRankTwoSlope n p • (x.val - p.1 • (1 : Mat)) := by
  subst p
  rw [Units.val_pow_eq_pow_val]
  exact pow_affine x.val n _ _ rfl rfl

theorem weyl_eq (x : GeneralLinear 2 F) (n : ℕ) {p : F × F} (hp : kpRankTwoParameters x = p) :
    BaseChange.weylDiscriminant (x ^ n) =
      (kpRankTwoSlope n p ^ 2 * x.val.det / x.val.det ^ n) * BaseChange.weylDiscriminant x := by
  have h : 4 * (x ^ n).val.det - (x ^ n).val.trace ^ 2 =
      kpRankTwoSlope n p ^ 2 * (4 * x.val.det - x.val.trace ^ 2) := by
    rw [pow_eq x n hp]
    exact discr_affine x.val p.1 _ _
  have hd : (x ^ n).val.det = x.val.det ^ n := by
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow]
  rw [hd] at h
  rw [BaseChange.weylDiscriminant_fin_two, BaseChange.weylDiscriminant_fin_two, hd]
  have h0 := x.det_ne_zero
  field_simp
  linear_combination h

end Langlands.KazhdanPatterson.RankTwoPower

namespace Langlands.KazhdanPatterson

/-- Weyl factor transformation in the invariant coordinates of rank-two transfer. -/
def KPRankTwoSlopeWeylStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (x : GeneralLinear 2 F) (n : ℕ) {p : F × F}, kpRankTwoParameters x = p →
    kpWeylDiscriminantFactor (x ^ n) =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (kpRankTwoSlope n p ^ 2 * (p.1 ^ 2 - p.2) / (p.1 ^ 2 - p.2) ^ n)) *
        kpWeylDiscriminantFactor x

theorem kpRankTwoSlopeWeyl : KPRankTwoSlopeWeylStatement := by
  intro F _ _ _ _ _ x n p hp
  have hd : p.1 ^ 2 - p.2 = x.val.det := by subst p; simp [kpRankTwoParameters]
  rw [kpWeylDiscriminantFactor, kpWeylDiscriminantFactor, RankTwoPower.weyl_eq x n hp,
    map_mul, Real.sqrt_mul (AbsoluteValue.nonneg _ _), hd]

end Langlands.KazhdanPatterson
