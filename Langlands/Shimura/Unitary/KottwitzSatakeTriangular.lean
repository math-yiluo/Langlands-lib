import Langlands.Shimura.Unitary.KottwitzSatakeDisplacement

/-! # Triangular Cayley coordinates on the upper unipotent subgroup -/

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
variable [Module.Finite ℚ A]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "U" => upperUnipotentGroup C e
local notation "V" => upperSkewTensor C e
local notation "F" => upperTensorFiltration C e
local notation "T" => upperUnipotentTensor C e
local notation "Vd" => upperSkewDegree C e
set_option quotPrecheck false in
local notation "W" => (∀ d : Fin n, Vd d)

variable (hn : 0 < n) (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)

local notation "grade" => upperSkewGrading C e hn f he

private theorem grade_sub_eq_of_mem (d : Fin n) (x y z : V)
    (h : (x : R) - (y : R) - (z : R) ∈ F (d.val + 1)) :
    grade x d - grade y d = grade z d := by
  have h' : (↑(x - y) : R) - (z : R) ∈ F (d.val + 1) := h
  have hd := (upperSkewGrading_agree_iff C e hn f he (d.val + 1) (x - y) z).mpr h'
    d (Nat.lt_succ_self _)
  simpa only [map_sub, Pi.sub_apply] using hd

theorem upperSkewGrading_displacement (t : G)
    (ht : ∀ i, ∃ a, pointMatrices C e t i = Matrix.diagonal a) (x : V) (d : Fin n) :
    grade (upperSkewDisplacement C e t ht x) d =
      upperSkewDegreeDisplacement C e t ht d (grade x d) := by
  apply Subtype.ext
  apply C.coordinatesOver_injective e
  funext i
  ext k l
  obtain ⟨a, ha⟩ := ht i
  change C.coordinatesOver e
      (upperSkewDegreeProjection C e hn f he d (upperSkewDisplacement C e t ht x) : R) i k l =
    C.coordinatesOver e
      (displacementTensor t (upperSkewDegreeProjection C e hn f he d x : R)) i k l
  rw [coordinatesOver_upperSkewDegreeProjection, coordinatesOver_displacementTensor C e ha,
    coordinatesOver_upperSkewDegreeProjection]
  split_ifs
  · exact coordinatesOver_displacementTensor C e ha x k l
  · rw [mul_zero]

variable [CharZero S]

local notation "ca" => upperUnipotentCayley C e hn

/-- Cayley coordinates of an upper unipotent point, by superdiagonal. -/
def upperUnipotentGradedCoordinates : U ≃ W :=
  (ca).symm.trans (grade).toEquiv

omit [Module.Finite ℚ A] in
private theorem cayleyLeft_diff_mod (g : U) {d : ℕ} {x y : V}
    (h : (x : R) - (y : R) ∈ F d) :
    ((ca).symm (g * ca x) : R) - ((ca).symm (g * ca y) : R) - ((x : R) - (y : R)) ∈
      F (d + 1) := by
  have hxy := (upperUnipotentCayley_diff_mem_iff C e hn d x y).mpr h
  have hmul := upperUnipotentTensor_mul_diff C e
    (a := g) (a' := g) (by rw [sub_self]; exact (F d).zero_mem) hxy
  simp only [sub_self, zero_add] at hmul
  apply upperUnipotentCayley_symm_diff_mod C e hn h
  have hca := upperUnipotentCayley_diff_mod C e hn h
  convert (F (d + 1)).add_mem hmul hca using 1
  abel

local notation "Φ" => upperUnipotentGradedCoordinates C e hn f he

/-- The correction to the identity for left translation in graded Cayley coordinates. -/
def upperUnipotentTranslationCorrection (g : U) (x : W) : W :=
  Φ (g * (Φ).symm x) - x

theorem upperUnipotentTranslationCorrection_dep (g : U) (d : Fin n) (x y : W)
    (h : ∀ j : Fin n, j.val < d.val → x j = y j) :
    upperUnipotentTranslationCorrection C e hn f he g x d =
      upperUnipotentTranslationCorrection C e hn f he g y d := by
  let a := (grade).symm x
  let b := (grade).symm y
  have hab : (a : R) - (b : R) ∈ F d.val :=
    (upperSkewGrading_agree_iff C e hn f he d.val a b).mp (by simpa only [a, b,
      LinearEquiv.apply_symm_apply] using h)
  have hd := grade_sub_eq_of_mem C e hn f he d _ _ (a - b)
    (cayleyLeft_diff_mod C e hn g hab)
  change grade ((ca).symm (g * ca a)) d - x d = grade ((ca).symm (g * ca b)) d - y d
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  simpa only [map_sub, Pi.sub_apply, a, b, LinearEquiv.apply_symm_apply] using hd

/-- The correction to the identity after removing the graded linear part of displacement. -/
def upperUnipotentDisplacementCorrection (t : G)
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t) (x : W) : W := fun d =>
  (upperSkewDegreeDisplacementEquiv C e t ht d).symm
    (grade (cayleyDisplacement C e hn t ht.diagonal ((grade).symm x)) d) - x d

theorem upperUnipotentDisplacementCorrection_dep (t : G)
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t) (d : Fin n) (x y : W)
    (h : ∀ j : Fin n, j.val < d.val → x j = y j) :
    upperUnipotentDisplacementCorrection C e hn f he t ht x d =
      upperUnipotentDisplacementCorrection C e hn f he t ht y d := by
  let a := (grade).symm x
  let b := (grade).symm y
  let L := upperSkewDegreeDisplacementEquiv C e t ht d
  let D := cayleyDisplacement C e hn t ht.diagonal
  have hab : (a : R) - (b : R) ∈ F d.val :=
    (upperSkewGrading_agree_iff C e hn f he d.val a b).mp (by simpa only [a, b,
      LinearEquiv.apply_symm_apply] using h)
  have hd := grade_sub_eq_of_mem C e hn f he d (D a) (D b)
    (upperSkewDisplacement C e t ht.diagonal (a - b))
    (cayleyDisplacement_diff_mod C e hn t ht.diagonal hab)
  rw [upperSkewGrading_displacement C e hn f he t ht.diagonal] at hd
  change grade (D a) d - grade (D b) d = L (grade (a - b) d) at hd
  change L.symm (grade (D a) d) - x d = L.symm (grade (D b) d) - y d
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  have hL := congrArg L.symm hd
  simpa only [map_sub, Pi.sub_apply, LinearEquiv.symm_apply_apply, a, b,
    LinearEquiv.apply_symm_apply] using hL

end Langlands.Shimura.KottwitzLocal
