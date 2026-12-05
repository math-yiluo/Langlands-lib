import Langlands.Shimura.Unitary.KottwitzSatakeCayleyFiltration
import Langlands.Shimura.Unitary.KottwitzSatakeSkewGrading

/-! # The linear part of regular torus displacement -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "U" => upperUnipotentGroup C e
local notation "V" => upperSkewTensor C e
local notation "F" => upperTensorFiltration C e
local notation "ρ" => σ.rationalInvolution.baseChange S
local notation "T" => upperUnipotentTensor C e

private def pointTensorValue : G →* R := (Units.coeHom R).comp pointTensorUnit

local notation "P" => pointTensorValue (σ := σ) (S := S)

/-- Inverse conjugation by the tensor part of a similitude point. -/
def inverseConjugationTensor (t : G) : R →ₗ[S] R :=
  LinearMap.mulLeftRight S (P t⁻¹, P t)

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem inverseConjugationTensor_apply (t : G) (x : R) :
    inverseConjugationTensor t x = P t⁻¹ * x * P t := rfl

theorem diagonalEntry_ne_zero {t : G} {i : K →+* ℂ} {a : Fin n → PadicAlgCl p}
    (ha : pointMatrices C e t i = Matrix.diagonal a) (k : Fin n) : a k ≠ 0 := by
  intro hz
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) (PadicAlgCl p) => M k k)
    (pointMatrices_inv_mul C e t i)
  simp only [ha, Matrix.mul_diagonal, hz, mul_zero, Matrix.one_apply_eq] at h
  exact zero_ne_one h

theorem coordinatesOver_inverseConjugationTensor {t : G} {i : K →+* ℂ}
    {a : Fin n → PadicAlgCl p} (ha : pointMatrices C e t i = Matrix.diagonal a)
    (x : R) (k l : Fin n) :
    C.coordinatesOver e (inverseConjugationTensor t x) i k l =
      (a l / a k) * C.coordinatesOver e x i k l := by
  have hcancel : P t * P t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h := congrArg (fun z : R => C.coordinatesOver e z i k l)
    (show P t * inverseConjugationTensor t x = x * P t by
      rw [inverseConjugationTensor_apply, ← mul_assoc, ← mul_assoc, hcancel, one_mul])
  have h₁ : C.coordinatesOver e (P t) i = pointMatrices C e t i := rfl
  simp only [map_mul, Pi.mul_apply, h₁, ha, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have hne := diagonalEntry_ne_zero C e ha k
  let z : PadicAlgCl p := C.coordinatesOver e x i k l
  let z' : PadicAlgCl p := C.coordinatesOver e (inverseConjugationTensor t x) i k l
  change a k * z' = z * a l at h
  change z' = (a l / a k) * z
  calc
    z' = (a k)⁻¹ * (a k * z') := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (a l / a k) * z := by
      rw [h, div_eq_mul_inv]
      ring

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem involution_pointTensorValue (t : G) :
    ρ (P t) = (t.1.2 : S) • P t⁻¹ := by
  have hcancel : P t⁻¹ * P t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have ht : P t * ρ (P t) = algebraMap S R (t.1.2 : S) :=
    ((ρ).mem_similitudes_iff _).mp t.2
  calc
    ρ (P t) = P t⁻¹ * (P t * ρ (P t)) := by rw [← mul_assoc, hcancel, one_mul]
    _ = (t.1.2 : S) • P t⁻¹ := by
      rw [ht, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem inverseConjugationTensor_involution (t : G) (x : R) :
    ρ (inverseConjugationTensor t x) = inverseConjugationTensor t (ρ x) := by
  let m := AlgebraInvolution.Points.multiplier σ.rationalInvolution S
  have hinv : ((t⁻¹).1.2 : S) = (t.1.2 : S)⁻¹ := by
    change (m t⁻¹ : S) = (m t : S)⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val]
  simp only [inverseConjugationTensor_apply, AlgebraInvolution.apply_mul,
    involution_pointTensorValue, inv_inv, hinv, mul_smul_comm, smul_mul_assoc, smul_smul,
    inv_mul_cancel₀ t.1.2.ne_zero, one_smul, mul_assoc]

theorem inverseConjugationTensor_mem_filtration {t : G}
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a)
    {d : ℕ} {x : R} (hx : x ∈ F d) : inverseConjugationTensor t x ∈ F d := by
  intro i k l h
  obtain ⟨a, ha⟩ := ht i
  rw [coordinatesOver_inverseConjugationTensor C e ha, hx i k l h, mul_zero]

private theorem inverseConjugationTensor_mem_skew {t : G}
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a)
    {x : R} (hx : x ∈ V) : inverseConjugationTensor t x ∈ V := by
  obtain ⟨hf, hs⟩ := (mem_upperSkewTensor_iff C e).mp hx
  refine (mem_upperSkewTensor_iff C e).mpr ⟨inverseConjugationTensor_mem_filtration C e ht hf, ?_⟩
  rw [inverseConjugationTensor_involution, hs, map_neg]

/-- The linear map `1 - Ad(t⁻¹)` on the tensor algebra. -/
def displacementTensor (t : G) : R →ₗ[S] R :=
  LinearMap.id - inverseConjugationTensor t

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem displacementTensor_apply (t : G) (x : R) :
    displacementTensor t x = x - inverseConjugationTensor t x := rfl

theorem coordinatesOver_displacementTensor {t : G} {i : K →+* ℂ}
    {a : Fin n → PadicAlgCl p} (ha : pointMatrices C e t i = Matrix.diagonal a)
    (x : R) (k l : Fin n) :
    C.coordinatesOver e (displacementTensor t x) i k l =
      (1 - a l / a k) * C.coordinatesOver e x i k l := by
  rw [displacementTensor_apply, map_sub, Pi.sub_apply, Matrix.sub_apply,
    coordinatesOver_inverseConjugationTensor C e ha, sub_mul, one_mul]

/-- The linear displacement on the strict upper skew space. -/
def upperSkewDisplacement (t : G) (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a) :
    V →ₗ[S] V :=
  ((displacementTensor t).comp (V).subtype).codRestrict V fun x =>
    (V).sub_mem x.2 (inverseConjugationTensor_mem_skew C e ht x.2)

/-- The linear displacement preserves each superdiagonal space. -/
def upperSkewDegreeDisplacement (t : G)
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a) (d : Fin n) :
    upperSkewDegree C e d →ₗ[S] upperSkewDegree C e d :=
  ((displacementTensor t).comp (upperSkewDegree C e d).subtype).codRestrict
    (upperSkewDegree C e d) fun x => by
      refine ⟨(upperSkewDisplacement C e t ht ⟨x, x.2.1⟩).2, ?_⟩
      intro i k l h
      obtain ⟨a, ha⟩ := ht i
      change C.coordinatesOver e (displacementTensor t (x : R)) i k l = 0
      rw [coordinatesOver_displacementTensor C e ha, upperSkewDegree_zero_of_ne C e x.2 i h,
        mul_zero]

theorem displacementTensor_injective_on_skew {t : G}
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t) {x : R}
    (hx : x ∈ V) (h : displacementTensor t x = 0) : x = 0 := by
  apply C.coordinatesOver_injective e
  rw [map_zero]
  funext i
  ext k l
  obtain ⟨a, hainj, ha⟩ := ht i
  by_cases hkl : l.val < k.val + 1
  · exact ((mem_upperSkewTensor_iff C e).mp hx).1 i k l hkl
  · have hfactor : 1 - a l / a k ≠ 0 := by
      intro hz
      have he := (div_eq_iff (diagonalEntry_ne_zero C e ha k)).mp (sub_eq_zero.mp hz).symm
      have := Fin.ext_iff.mp (hainj (by simpa only [one_mul] using he))
      omega
    have he := coordinatesOver_displacementTensor C e ha x k l
    rw [h, map_zero, Pi.zero_apply, Matrix.zero_apply] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hfactor

variable [Module.Finite ℚ A]

/-- The regular linear displacement is invertible on every superdiagonal. -/
def upperSkewDegreeDisplacementEquiv (t : G)
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t) (d : Fin n) :
    upperSkewDegree C e d ≃ₗ[S] upperSkewDegree C e d := by
  let L := upperSkewDegreeDisplacement C e t ht.diagonal d
  have hL : Function.Injective L := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hzero : displacementTensor t ((x : R) - (y : R)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val he)
    exact displacementTensor_injective_on_skew C e ht ((V).sub_mem x.2.1 y.2.1) hzero
  exact LinearEquiv.ofBijective L ⟨hL, LinearMap.surjective_of_injective hL⟩

private def conjugationPoint (t : G)
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a) (u : U) : U :=
  ⟨t⁻¹ * (u : G) * t, conj_inv_mem_upperUnipotentGroup C e ht u.2⟩

private theorem tensor_conjugationPoint (t : G)
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a) (u : U) :
    T (conjugationPoint C e t ht u) = inverseConjugationTensor t (T u) := by
  change P (t⁻¹ * (u : G) * t) = P t⁻¹ * P (u : G) * P t
  rw [map_mul, map_mul]

private theorem commutator_eq_conjugation (t : G)
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a) (u : U) :
    upperUnipotentCommutator C e t ht u = (conjugationPoint C e t ht u)⁻¹ * u := by
  apply Subtype.ext
  change t⁻¹ * (u : G)⁻¹ * t * (u : G) = (t⁻¹ * (u : G) * t)⁻¹ * (u : G)
  group

variable [CharZero S] (hn : 0 < n)

local notation "ca" => upperUnipotentCayley C e hn

/-- The regular torus commutator in Cayley coordinates. -/
def cayleyDisplacement (t : G)
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a) (x : V) : V :=
  (ca).symm (upperUnipotentCommutator C e t ht (ca x))

theorem cayleyDisplacement_diff_mod (t : G)
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a)
    {d : ℕ} {x y : V} (h : (x : R) - (y : R) ∈ F d) :
    (cayleyDisplacement C e hn t ht x : R) - (cayleyDisplacement C e hn t ht y : R) -
      displacementTensor t ((x : R) - (y : R)) ∈ F (d + 1) := by
  let a := ca x
  let b := ca y
  let a' := conjugationPoint C e t ht a
  let b' := conjugationPoint C e t ht b
  let φ := inverseConjugationTensor t
  let z : R := (x : R) - (y : R)
  have hz : displacementTensor t z ∈ F d :=
    (F d).sub_mem h (inverseConjugationTensor_mem_filtration C e ht h)
  apply upperUnipotentCayley_symm_diff_mod C e hn hz
  have hab : T a - T b ∈ F d := (upperUnipotentCayley_diff_mem_iff C e hn d x y).mpr h
  have hc : T a' - T b' = φ (T a - T b) := by
    rw [show T a' = φ (T a) from tensor_conjugationPoint C e t ht a,
      show T b' = φ (T b) from tensor_conjugationPoint C e t ht b, map_sub]
  have hab' : T a' - T b' ∈ F d := hc.symm ▸ inverseConjugationTensor_mem_filtration C e ht hab
  have hinv := upperUnipotentTensor_inv_diff C e hab'
  have hinvd : T a'⁻¹ - T b'⁻¹ ∈ F d := by
    simpa only [add_sub_cancel_right] using (F d).sub_mem
      (upperTensorFiltration_anti C e (Nat.le_succ d) hinv) hab'
  have hmul := upperUnipotentTensor_mul_diff C e hinvd hab
  have hca : T a - T b - (2 : S) • z ∈ F (d + 1) := upperUnipotentCayley_diff_mod C e hn h
  have hca' : T a' - T b' - (2 : S) • φ z ∈ F (d + 1) := by
    rw [hc, ← map_smul, ← map_sub]
    exact inverseConjugationTensor_mem_filtration C e ht hca
  change T (upperUnipotentCommutator C e t ht a) - T (upperUnipotentCommutator C e t ht b) -
    (2 : S) • displacementTensor t z ∈ F (d + 1)
  rw [commutator_eq_conjugation, commutator_eq_conjugation]
  have he : T (a'⁻¹ * a) - T (b'⁻¹ * b) - (2 : S) • displacementTensor t z =
      (T (a'⁻¹ * a) - T (b'⁻¹ * b) - ((T a'⁻¹ - T b'⁻¹) + (T a - T b))) +
      (T a'⁻¹ - T b'⁻¹ + (T a' - T b')) +
      (T a - T b - (2 : S) • z) - (T a' - T b' - (2 : S) • φ z) := by
    rw [displacementTensor_apply, smul_sub]
    abel
  change T (a'⁻¹ * a) - T (b'⁻¹ * b) - (2 : S) • displacementTensor t z ∈ F (d + 1)
  rw [he]
  exact (F (d + 1)).sub_mem ((F (d + 1)).add_mem ((F (d + 1)).add_mem hmul hinv) hca) hca'

end Langlands.Shimura.KottwitzLocal
