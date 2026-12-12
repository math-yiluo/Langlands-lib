import Langlands.Algebra.CentralSimple.UnitaryLocalDeterminant
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PowerBasis

/-! # The power-basis Hermitian form for a regular representation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix TensorProduct

namespace Langlands.Shimura.HarrisClozel

open AlgebraInvolution FiniteUnitary
open Langlands.GroupScheme.SU3Root Langlands.CentralSimple.UnitaryLocalWitt

variable {k B : Type*} [Field k] [CommRing B] [Nontrivial B] [Algebra k B]
  (b : PowerBasis k B)

private def lastPower : Fin b.dim := ⟨b.dim - 1, Nat.sub_lt b.dim_pos Nat.one_pos⟩

/-- The matrix of the pairing that takes the top power-basis coefficient of a product. -/
def powerBasisTopCoefficientGram : Matrix (Fin b.dim) (Fin b.dim) k :=
  fun i j => b.basis.repr (b.basis i * b.basis j) (lastPower b)

theorem powerBasisTopCoefficientGram_transpose :
    (powerBasisTopCoefficientGram b)ᵀ = powerBasisTopCoefficientGram b := by
  ext i j
  exact congrArg (fun x : B => b.basis.repr x (lastPower b)) (mul_comm _ _)

private theorem topCoefficientGram_apply_of_le (i j : Fin b.dim)
    (h : i.val + j.val ≤ b.dim - 1) :
    powerBasisTopCoefficientGram b i j = if i.val + j.val = b.dim - 1 then 1 else 0 := by
  let t : Fin b.dim := ⟨i.val + j.val, by have := b.dim_pos; omega⟩
  have hp : b.basis i * b.basis j = b.basis t := by
    rw [b.basis_eq_pow, b.basis_eq_pow, b.basis_eq_pow, ← pow_add]
  change b.basis.repr (b.basis i * b.basis j) (lastPower b) = _
  rw [hp, b.basis.repr_self, Finsupp.single_apply]
  simp only [Fin.ext_iff, t, lastPower]

/-- The top-coefficient Gram matrix has the same determinant as the maximal-Witt matrix. -/
theorem powerBasisTopCoefficientGram_det :
    (powerBasisTopCoefficientGram b).det = (maxWittGram k b.dim).det := by
  classical
  let J := maxWittGram k b.dim
  let H := powerBasisTopCoefficientGram b
  have hentry (i j : Fin b.dim) : (J * H) i j = H i.rev j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp [J, maxWittGram]
    · intro l _ hl
      simp [J, maxWittGram, Ne.symm hl]
    · simp
  have htri : (J * H).IsUpperTriangular := by
    intro i j hji
    rw [hentry]
    have hv := i.isLt
    change j.val < i.val at hji
    change powerBasisTopCoefficientGram b i.rev j = 0
    rw [topCoefficientGram_apply_of_le b i.rev j (by simp only [Fin.val_rev]; omega)]
    exact ite_eq_right (by simp only [Fin.val_rev]; omega)
  have hdiag (i : Fin b.dim) : (J * H) i i = 1 := by
    rw [hentry]
    change powerBasisTopCoefficientGram b i.rev i = 1
    have hv := i.isLt
    rw [topCoefficientGram_apply_of_le b i.rev i (by simp only [Fin.val_rev]; omega)]
    simp only [Fin.val_rev]
    split_ifs <;> first | rfl | omega
  have hjh : (J * H).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [hdiag]
  have hj : (J * J).det = 1 := by rw [maxWittGram_sq, Matrix.det_one]
  rw [Matrix.det_mul] at hjh hj
  exact (mul_left_cancel₀ (Matrix.isUnits_det_units (maxWittUnit b.dim : _ˣ)).ne_zero
    (hjh.trans hj.symm) : H.det = J.det)

/-- Left multiplication is self-adjoint for the top-coefficient pairing. -/
theorem powerBasisTopCoefficientGram_leftMul (x : B) :
    powerBasisTopCoefficientGram b * Algebra.leftMulMatrix b.basis x =
      (Algebra.leftMulMatrix b.basis x)ᵀ * powerBasisTopCoefficientGram b := by
  classical
  let f := b.basis.coord (lastPower b)
  have hs (u v : B) :
      (∑ l, b.basis.repr v l * f (u * b.basis l)) = f (u * v) := by
    calc
      _ = f (u * ∑ l, b.basis.repr v l • b.basis l) := by
        rw [Finset.mul_sum, map_sum]
        simp only [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      _ = _ := by rw [b.basis.sum_repr]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, powerBasisTopCoefficientGram,
    Algebra.leftMulMatrix_eq_repr_mul]
  change (∑ l, f (b.basis i * b.basis l) * b.basis.repr (x * b.basis j) l) =
    ∑ l, b.basis.repr (x * b.basis i) l * f (b.basis l * b.basis j)
  simp only [mul_comm (f (b.basis i * b.basis _)), mul_comm _ (b.basis j), hs]
  congr 1
  ac_rfl

universe v

variable {R L : Type v} [Field R] [ValuativeRel R] [TopologicalSpace R]
  [IsNonarchimedeanLocalField R] [Field L] [Algebra R L] [NeZero (2 : L)]
  [Algebra.IsQuadraticExtension R L] [Algebra.IsSeparable R L]
  [Algebra k R] [Algebra k L] [IsScalarTower k R L]
  (c : AlgebraInvolution R L) (hc : ∀ l, (fieldInvolution R L).bar l = c l)

local notation "M" => Matrix (Fin b.dim) (Fin b.dim) L
local notation "θ" => matrixTranspose c b.dim

include hc in
/-- The base-changed regular representation admits coordinates in which coefficient
conjugation is the adjoint of the maximal-Witt form. -/
theorem exists_powerBasis_unitaryRegularRepresentation :
    ∃ j : L ⊗[k] B →ₐ[L] M, Function.Injective j ∧
      ∀ (l : L) (x : B), j (c l ⊗ₜ[k] x) = maxWittAdjoint c b.dim (j (l ⊗ₜ[k] x)) := by
  classical
  let H₀ := powerBasisTopCoefficientGram b
  let H := H₀.map (algebraMap k L)
  let J := maxWittUnit (C := L) b.dim
  have hcMap (a : k) : c (algebraMap k L a) = algebraMap k L a := by
    rw [IsScalarTower.algebraMap_apply k R L, apply_algebraMap]
  have hdet : H.det = (J : M).det := by
    change ((algebraMap k L).mapMatrix (powerBasisTopCoefficientGram b)).det = (J : M).det
    rw [← RingHom.map_det, powerBasisTopCoefficientGram_det, RingHom.map_det]
    congr 1
    ext i j
    change algebraMap k L (maxWittGram k b.dim i j) = maxWittGram L b.dim i j
    simp [maxWittGram]
  have hHu : IsUnit H := by
    apply (Matrix.isUnit_iff_isUnit_det H).mpr
    rw [hdet]
    exact Matrix.isUnits_det_units J
  let G := hHu.unit
  have hG : (θ) (G : M) = G := by
    ext i j
    change c (algebraMap k L (H₀ j i)) = algebraMap k L (H₀ i j)
    rw [hcMap]
    exact congrArg (algebraMap k L) (congrFun (congrFun
      (powerBasisTopCoefficientGram_transpose b) i) j)
  have hJ : (θ) (J : M) = J := maxWittGram_selfAdjoint c b.dim
  have hratio : c 1 * 1 * (G : M).det = (J : M).det := by
    rw [apply_one, one_mul, one_mul]
    exact hdet
  obtain ⟨P, hP⟩ := exists_congruence_of_det_ratio_norm c hc J G hJ hG hratio
  let ρ := Algebra.leftMulMatrix (b.basis.baseChange L)
  let f := matrixBasisChange (R := L) P
  refine ⟨f.toAlgHom.comp ρ, f.injective.comp (Algebra.leftMulMatrix_injective _), ?_⟩
  intro l x
  let X := (Algebra.leftMulMatrix b.basis x).map (algebraMap k L)
  have hρ (z : L) : ρ (z ⊗ₜ[k] x) = z • X := by
    ext i j
    simp only [ρ, X, Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.baseChange_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, Module.Basis.baseChange_repr_tmul,
      Matrix.smul_apply, Matrix.map_apply, Algebra.smul_def]
    exact mul_comm _ _
  have hθ : (θ) (ρ (l ⊗ₜ[k] x)) = c l • Xᵀ := by
    rw [hρ]
    ext i j
    simp only [matrixTranspose_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      AlgebraInvolution.apply_mul, X, Matrix.map_apply, hcMap]
    exact mul_comm _ _
  have hHX : H * X = Xᵀ * H := by
    have h := congrArg (fun Y : Matrix (Fin b.dim) (Fin b.dim) k => Y.map (algebraMap k L))
      (powerBasisTopCoefficientGram_leftMul b x)
    simpa only [Matrix.map_mul, Matrix.transpose_map] using h
  have hadj : (θ).adjoint G hG (ρ (l ⊗ₜ[k] x)) = ρ (c l ⊗ₜ[k] x) := by
    have he : (G : M) * ρ (c l ⊗ₜ[k] x) = (θ) (ρ (l ⊗ₜ[k] x)) * (G : M) := by
      change H * ρ (c l ⊗ₜ[k] x) = _
      rw [hθ, hρ, Matrix.mul_smul, Matrix.smul_mul, hHX]
      rfl
    rw [adjoint_apply, mul_assoc, ← he, ← mul_assoc, Units.inv_mul, one_mul]
  change f (ρ (c l ⊗ₜ[k] x)) = maxWittAdjoint c b.dim (f (ρ (l ⊗ₜ[k] x)))
  rw [← hadj]
  exact matrixBasisChange_adjoint (θ) G J P hG hJ hP _

end Langlands.Shimura.HarrisClozel
