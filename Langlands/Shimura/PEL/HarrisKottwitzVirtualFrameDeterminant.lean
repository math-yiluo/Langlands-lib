import Langlands.Shimura.PEL.HarrisKottwitzVirtualPeriodGram

/-! # Determinant comparison for a frame and a period pairing -/
noncomputable section
open Module
open scoped Matrix TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open VirtualForms

section Frame
variable {J F T S I : Type} [Field J] [Field F] [Algebra J F]
    [CommRing T] [Algebra J T] [AddCommGroup S] [Module F S]
    [Fintype I] [DecidableEq I] (b : Basis I J T) (v : Basis I F S)
    (ξ : T →ₗ[J] Module.Dual F S) (op : Module.Dual F S →ₗ[F] S)

/-- The evaluation of a linear frame on two chosen bases. -/
def frameMatrix : Matrix I I F := Matrix.of fun i j => ξ (b i) (v j)

/-- Gram matrix in the dual of a basis, for a form given by an operator. -/
def operatorMatrix : Matrix I I F := Matrix.of fun i j => v.dualBasis i (op (v.dualBasis j))

local notation "E" => frameMatrix b v ξ
local notation "O" => operatorMatrix v op
local notation "ι" => algebraMap J F
local notation "L" => Algebra.leftMulMatrix b

private theorem frameMatrix_op (i j : I) :
    ((E) * (O)) i j = ξ (b i) (op (v.dualBasis j)) := by
  rw [Matrix.mul_apply]
  conv_rhs => rw [← v.sum_repr (op (v.dualBasis j)), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  simp only [operatorMatrix, frameMatrix, Matrix.of_apply, Basis.dualBasis_apply]

private theorem frameMatrix_gram (i j : I) :
    ((E) * (O) * (E)ᵀ) i j = ξ (b i) (op (ξ (b j))) := by
  rw [Matrix.mul_apply]
  conv_rhs => rw [← v.dualBasis.sum_repr (ξ (b j)), map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [frameMatrix_op, map_smul, map_smul, smul_eq_mul, Basis.dualBasis_repr, mul_comm]
  rfl

private theorem frameMatrix_shift (x : T) (i j : I) :
    (((ι).mapMatrix (L x))ᵀ * ((E) * (O) * (E)ᵀ)) i j = ξ (b i * x) (op (ξ (b j))) := by
  rw [Matrix.mul_apply]
  conv_rhs => rw [mul_comm (b i), ← b.sum_repr (x * b i), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [frameMatrix_gram, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Algebra.leftMulMatrix_eq_repr_mul, map_smul, LinearMap.smul_apply, Algebra.smul_def]

variable (β : LinearMap.BilinForm J T)
local notation "G" => Matrix.of fun i j => β (b i) (b j)
private theorem periodMatrix_shift (y : T) (i j : I) :
    ((G) * (L y)) i j = β (b i) (b j * y) := by
  rw [Matrix.mul_apply]
  conv_rhs => rw [mul_comm (b j), ← b.sum_repr (y * b j), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- A multiplicative shift in the first argument of the frame pairing and one
in the second argument of the rational pairing give a norm on each side. -/
theorem frameMatrix_det (x y : T) (d : F)
    (h : ∀ s t, ξ (s * x) (op (ξ t)) = d * (ι) (β s (t * y))) :
    (ι) (Algebra.norm J x) * ((E).det ^ 2 * (O).det) =
      d ^ Fintype.card I * ((ι) (G).det * (ι) (Algebra.norm J y)) := by
  have he : ((ι).mapMatrix (L x))ᵀ * ((E) * (O) * (E)ᵀ) =
      d • (ι).mapMatrix ((G) * (L y)) := by
    ext i j
    rw [frameMatrix_shift, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, periodMatrix_shift, h]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_smul,
    ← RingHom.map_det, Matrix.det_mul, map_mul,
    ← Algebra.norm_eq_matrix_det, ← Algebra.norm_eq_matrix_det] at hd
  rw [← hd]
  ring

end Frame
section Period
variable {J F M S I : Type} [Field J] [CharZero J] [Field F] [CharZero F] [Algebra J F]
    [Field M] [CharZero M] [AddCommGroup S] [Module F S] [Fintype I] [DecidableEq I]
    (b : Basis I ℚ M) (v : Basis I F S) (β : LinearMap.BilinForm ℚ M)

include b in
private theorem norm_baseChange_one (J : Type) [Field J] [CharZero J] (x : M) :
    Algebra.norm J ((1 : J) ⊗ₜ[ℚ] x) = algebraMap ℚ J (Algebra.norm ℚ x) := by
  rw [Algebra.norm_eq_matrix_det (b.baseChange J), Algebra.norm_eq_matrix_det b,
    RingHom.map_det]
  congr 1
  ext i j
  simp only [Algebra.leftMulMatrix_eq_repr_mul, Basis.baseChange_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Basis.baseChange_repr_tmul,
    RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.smul_def, mul_one]

include b in
private theorem gram_baseChange (J : Type) [Field J] [CharZero J] :
    (Matrix.of fun i j => β.baseChange J (b.baseChange J i) (b.baseChange J j)).det =
      algebraMap ℚ J (Matrix.of fun i j => β (b i) (b j)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Basis.baseChange_apply,
    LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, mul_one]

variable (alg : Algebra ℚ M) (φ : LinearMap.BilinForm ℚ M)
local notation "T" => J ⊗[ℚ] M
local notation "ι" => algebraMap J F
local notation "ρ" => algebraMap ℚ F
local notation "G" => Matrix.of fun i j => φ (b i) (b j)

/-- Cancel the common nonzero multiplier `c` after comparing the two determinants. -/
theorem periodGram_det (ξ : (J ⊗[ℚ] M) →ₗ[J] Module.Dual F S) (op : Module.Dual F S →ₗ[F] S)
    (a c a₀ : M) (hc : c ≠ 0) (z : T) (d : F)
    (h : ∀ x y, ξ (x * (1 ⊗ₜ[ℚ] (a * c))) (op (ξ y)) =
      d * (ι) (periodGram J alg φ x (y * (z * (1 ⊗ₜ[ℚ] (c * a₀)))))) :
    let E := Matrix.of fun i j => ξ (1 ⊗ₜ[ℚ] b i) (v j)
    (ρ) (Algebra.norm ℚ a) * (E.det ^ 2 * (operatorMatrix v op).det) =
      d ^ Fintype.card I * ((ρ) (G).det * ((ι) (Algebra.norm J z) * (ρ) (Algebra.norm ℚ a₀))) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  have hd := frameMatrix_det (b.baseChange J) v ξ op (φ.baseChange J)
    (1 ⊗ₜ[ℚ] (a * c)) (z * (1 ⊗ₜ[ℚ] (c * a₀))) d h
  have hi (r : ℚ) : (ι) (algebraMap ℚ J r) = (ρ) r := by
    exact (IsScalarTower.algebraMap_apply ℚ J F r).symm
  rw [norm_baseChange_one b, hi, gram_baseChange b φ, hi, map_mul (Algebra.norm J),
    norm_baseChange_one b, map_mul (ι), hi, map_mul (Algebra.norm ℚ), map_mul (Algebra.norm ℚ),
    map_mul (ρ), map_mul (ρ)] at hd
  have hE : frameMatrix (b.baseChange J) v ξ =
      Matrix.of fun i j => ξ (1 ⊗ₜ[ℚ] b i) (v j) := by
    ext i j
    rw [frameMatrix, Matrix.of_apply, Matrix.of_apply, Basis.baseChange_apply]
  rw [hE] at hd
  have hne : (ρ) (Algebra.norm ℚ c) ≠ 0 :=
    ((IsUnit.mk0 _ hc).map (Algebra.norm ℚ) |>.map (ρ)).ne_zero
  dsimp only
  apply mul_left_cancel₀ hne
  linear_combination hd

end Period
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
