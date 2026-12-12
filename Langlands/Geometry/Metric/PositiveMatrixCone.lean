import Langlands.Algebra.MatrixPositiveLog
import Langlands.Group.FormSelfAdjointMean
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The real positive definite matrix cone and its congruences -/

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder Matrix.Norms.Frobenius

namespace Langlands.Geometry.Metric

/-- A positive definite real matrix represented by its matrix unit. -/
@[ext] structure PositiveMatrix (n : Type) [Fintype n] [DecidableEq n] where
  unit : GL n ℝ
  posDef : unit.val.PosDef

namespace PositiveMatrix

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

/-- The underlying matrix of a point in the positive cone. -/
def matrix (A : PositiveMatrix n) : Mat := A.unit.val

@[ext] theorem ext_matrix {A B : PositiveMatrix n} (h : A.matrix = B.matrix) : A = B :=
  PositiveMatrix.ext (Units.ext h)

instance : One (PositiveMatrix n) := ⟨⟨1, Matrix.PosDef.one⟩⟩

@[simp] theorem unit_one : (1 : PositiveMatrix n).unit = 1 := rfl
@[simp] theorem matrix_one : (1 : PositiveMatrix n).matrix = 1 := rfl

/-- Congruence by an invertible matrix. -/
def congr (g : GL n ℝ) (A : PositiveMatrix n) : PositiveMatrix n :=
  ⟨g * A.unit * star g, g.isUnit.posDef_star_right_conjugate_iff.mpr A.posDef⟩

@[simp] theorem unit_congr (g : GL n ℝ) (A : PositiveMatrix n) :
    (congr g A).unit = g * A.unit * star g := rfl

@[simp] theorem matrix_congr (g : GL n ℝ) (A : PositiveMatrix n) :
    (congr g A).matrix = g.val * A.matrix * star g.val := rfl

@[simp] theorem congr_one_left (A : PositiveMatrix n) : congr 1 A = A := by
  ext
  simp

theorem congr_mul (g h : GL n ℝ) (A : PositiveMatrix n) :
    congr (g * h) A = congr g (congr h A) := by
  apply PositiveMatrix.ext
  simp [star_mul, mul_assoc]

/-- Positive real powers given by the spectral calculus. -/
def power (A : PositiveMatrix n) (t : ℝ) : PositiveMatrix n :=
  ⟨Group.AlgebraicPolar.positivePower A.unit A.posDef t,
    Group.AlgebraicPolar.positivePower_posDef A.unit A.posDef t⟩

@[simp] theorem unit_power (A : PositiveMatrix n) (t : ℝ) :
    (power A t).unit = Group.AlgebraicPolar.positivePower A.unit A.posDef t := rfl

@[simp] theorem power_zero (A : PositiveMatrix n) : power A 0 = 1 := by
  apply PositiveMatrix.ext
  exact Group.FormSelfAdjointMean.positivePower_zero A.unit A.posDef

@[simp] theorem power_one (A : PositiveMatrix n) : power A 1 = A := by
  apply PositiveMatrix.ext
  exact Group.AlgebraicPolar.positivePower_one A.unit A.posDef

theorem unit_power_add (A : PositiveMatrix n) (s t : ℝ) :
    (power A (s + t)).unit = (power A s).unit * (power A t).unit :=
  Group.AlgebraicPolar.positivePower_add A.unit A.posDef s t

@[simp] theorem unit_power_neg (A : PositiveMatrix n) (t : ℝ) :
    (power A (-t)).unit = (power A t).unit⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simp only [← unit_power_add, neg_add_cancel, power_zero, unit_one]

@[simp] theorem star_unit (A : PositiveMatrix n) : star A.unit = A.unit :=
  Group.FormSelfAdjointMean.star_eq_self_of_posDef A.posDef

/-- The positive square root as a matrix unit. -/
def root (A : PositiveMatrix n) : GL n ℝ := (power A (1 / 2)).unit

@[simp] theorem root_mul_self (A : PositiveMatrix n) : root A * root A = A.unit :=
  Group.AlgebraicPolar.positivePower_half_sq A.unit A.posDef

@[simp] theorem star_root (A : PositiveMatrix n) : star (root A) = root A :=
  star_unit _

/-- The normalized second point, obtained by sending the first point to the identity. -/
def relative (A B : PositiveMatrix n) : PositiveMatrix n := congr (root A)⁻¹ B

@[simp] theorem congr_root (A : PositiveMatrix n) : congr (root A) 1 = A := by
  apply PositiveMatrix.ext
  simp

@[simp] theorem relative_self (A : PositiveMatrix n) : relative A A = 1 := by
  unfold relative
  nth_rw 2 [← congr_root A]
  rw [← congr_mul, inv_mul_cancel, congr_one_left]

@[simp] theorem congr_root_relative (A B : PositiveMatrix n) : congr (root A) (relative A B) = B := by
  rw [relative, ← congr_mul, mul_inv_cancel, congr_one_left]

open scoped Matrix.Norms.L2Operator in
/-- The matrix logarithm of a positive definite matrix. -/
def log (A : PositiveMatrix n) : Mat := CFC.log A.matrix

section Spectral
open scoped Matrix.Norms.L2Operator

@[simp] theorem log_one : log (1 : PositiveMatrix n) = 0 := by
  simp [log]

theorem log_isSelfAdjoint (A : PositiveMatrix n) : IsSelfAdjoint A.log :=
  IsSelfAdjoint.log

@[simp] theorem exp_log (A : PositiveMatrix n) : exp A.log = A.matrix :=
  CFC.exp_log _ A.posDef.isStrictlyPositive

/-- The exponential of a symmetric matrix, as an element of the positive cone. -/
def ofLog (X : Mat) (hX : IsSelfAdjoint X) : PositiveMatrix n :=
  ⟨(Matrix.isUnit_exp X).unit,
    Matrix.isStrictlyPositive_iff_posDef.mp ⟨hX.exp_nonneg, Matrix.isUnit_exp X⟩⟩

@[simp] theorem matrix_ofLog (X : Mat) (hX : IsSelfAdjoint X) :
    (ofLog X hX).matrix = exp X := (Matrix.isUnit_exp X).unit_spec

@[simp] theorem log_ofLog (X : Mat) (hX : IsSelfAdjoint X) :
    (ofLog X hX).log = X := by
  rw [log, matrix_ofLog, CFC.log_exp _ hX]

theorem log_injective : Function.Injective (log : PositiveMatrix n → Mat) := by
  intro A B h
  apply ext_matrix
  rw [← exp_log A, h, exp_log B]

theorem matrix_power (A : PositiveMatrix n) (t : ℝ) :
    (power A t).matrix = exp (t • A.log) := by
  change _ = exp (t • CFC.log A.unit.val)
  rw [MatrixPositiveLog.exp_smul_log_eq_conjDiagonal A.posDef.isStrictlyPositive t]
  simp [matrix, power, Group.AlgebraicPolar.positivePower,
    Group.AlgebraicMatrixPowers.conjugatedPower, Group.AlgebraicMatrixPowers.diagonalPower,
    MatrixPositiveLog.conjDiagonal, MulAut.conj_apply, Unitary.conjStarAlgAut_apply]
  rfl

@[simp] theorem log_power (A : PositiveMatrix n) (t : ℝ) : (power A t).log = t • A.log := by
  rw [log, matrix_power, CFC.log_exp _ ((IsSelfAdjoint.all t).smul A.log_isSelfAdjoint)]

@[simp] theorem power_mul (A : PositiveMatrix n) (s t : ℝ) : power (power A s) t = power A (t * s) := by
  apply log_injective
  simp [smul_smul]

@[simp] theorem root_one : root (1 : PositiveMatrix n) = 1 := by
  have h : power (1 : PositiveMatrix n) (1 / 2) = 1 := by
    apply log_injective
    simp
  rw [root, h, unit_one]

theorem log_congr_unitary (u : unitary Mat) (A : PositiveMatrix n) :
    (congr (Unitary.toUnits u) A).log = (u : Mat) * A.log * star (u : Mat) := by
  let φ := Unitary.conjStarAlgAut ℝ Mat u
  have hφ : IsSelfAdjoint (φ A.log) := by
    change star (φ A.log) = φ A.log
    rw [← map_star, A.log_isSelfAdjoint.star_eq]
  have he : exp (φ A.log) = (congr (Unitary.toUnits u) A).matrix := by
    change exp ((Unitary.toUnits u).val * A.log * ((Unitary.toUnits u)⁻¹).val) = _
    rw [Matrix.exp_units_conj, exp_log]
    rfl
  change CFC.log (congr (Unitary.toUnits u) A).matrix = φ A.log
  rw [← he, CFC.log_exp _ hφ]

end Spectral

/-- The Frobenius norm squared is the sum of the squares of the entries. -/
theorem norm_sq_eq_sum (M : Mat) : ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs]

/-- The Frobenius norm squared is the trace of the matrix times its adjoint. -/
theorem norm_sq_eq_trace (M : Mat) : ‖M‖ ^ 2 = Matrix.trace (M * star M) := by
  rw [norm_sq_eq_sum]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]

@[simp] theorem norm_unitary_mul (u : unitary Mat) (M : Mat) : ‖(u : Mat) * M‖ = ‖M‖ := by
  have h : ‖(u : Mat) * M‖ ^ 2 = ‖M‖ ^ 2 := by
    simp only [norm_sq_eq_trace, star_mul]
    rw [Matrix.trace_mul_comm, mul_assoc (star M), ← mul_assoc (star (u : Mat)),
      Unitary.coe_star_mul_self, one_mul, Matrix.trace_mul_comm]
  nlinarith [norm_nonneg ((u : Mat) * M), norm_nonneg M]

@[simp] theorem norm_mul_unitary (u : unitary Mat) (M : Mat) : ‖M * (u : Mat)‖ = ‖M‖ := by
  have h : ‖M * (u : Mat)‖ ^ 2 = ‖M‖ ^ 2 := by
    simp only [norm_sq_eq_trace, star_mul]
    rw [mul_assoc, ← mul_assoc (u : Mat), Unitary.mul_star_self_of_mem u.property, one_mul]
  nlinarith [norm_nonneg (M * (u : Mat)), norm_nonneg M]

/-- The orthogonal change of normalization under a congruence. -/
def congrUnitary (g : GL n ℝ) (A : PositiveMatrix n) : unitary Mat := by
  let q := (root (congr g A))⁻¹ * g * root A
  have hq : q * star q = 1 := by
    simp only [q, star_mul, star_inv, star_root]
    have he : (root (congr g A)) * root (congr g A) = g * A.unit * star g := by simp
    calc
      _ = (root (congr g A))⁻¹ * (g * (root A * root A) * star g) *
          (root (congr g A))⁻¹ := by group
      _ = 1 := by rw [root_mul_self, ← he]; group
  exact ⟨q.val, q.isUnit.mem_unitary_of_mul_star_self (congrArg Units.val hq)⟩

theorem toUnits_congrUnitary (g : GL n ℝ) (A : PositiveMatrix n) :
    Unitary.toUnits (congrUnitary g A) = (root (congr g A))⁻¹ * g * root A :=
  Units.ext rfl

theorem relative_congr (g : GL n ℝ) (A B : PositiveMatrix n) :
    relative (congr g A) (congr g B) = congr (Unitary.toUnits (congrUnitary g A)) (relative A B) := by
  rw [relative, ← congr_mul, relative, ← congr_mul, toUnits_congrUnitary]
  congr 1
  group

/-- The affine-invariant distance formula on the positive definite cone. -/
def logDistance (A B : PositiveMatrix n) : ℝ := ‖(relative A B).log‖

theorem logDistance_congr (g : GL n ℝ) (A B : PositiveMatrix n) :
    logDistance (congr g A) (congr g B) = logDistance A B := by
  unfold logDistance
  rw [relative_congr, log_congr_unitary]
  simp only [← Unitary.coe_star, norm_mul_unitary, norm_unitary_mul]

@[simp] theorem logDistance_one (A : PositiveMatrix n) : logDistance 1 A = ‖A.log‖ := by
  simp [logDistance, relative]

/-- The positive-power segment joining two points of the cone. -/
def segment (A B : PositiveMatrix n) (t : ℝ) : PositiveMatrix n :=
  congr (root A) (power (relative A B) t)

@[simp] theorem segment_zero (A B : PositiveMatrix n) : segment A B 0 = A := by
  simp [segment]

@[simp] theorem segment_one (A B : PositiveMatrix n) : segment A B 1 = B := by
  simp [segment]

theorem congr_power_shift (A : PositiveMatrix n) (s t : ℝ) :
    congr (power A (-s / 2)).unit (power A t) = power A (t - s) := by
  apply PositiveMatrix.ext
  rw [unit_congr, star_unit, ← unit_power_add, ← unit_power_add]
  congr 2
  ring

end PositiveMatrix
end Langlands.Geometry.Metric
