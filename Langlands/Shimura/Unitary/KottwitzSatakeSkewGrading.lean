import Langlands.Shimura.Unitary.KottwitzSatakeMatrixPositions
import Langlands.Shimura.Unitary.KottwitzSatakeUnipotentCayley

/-! # Superdiagonal decomposition of strict upper skew tensors -/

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
local notation "V" => upperSkewTensor C e

/-- Strict upper skew tensors supported on one superdiagonal. -/
def upperSkewDegree (d : Fin n) : Submodule S R :=
  V ⊓ {
    carrier := {x | ∀ i (k l : Fin n), l.val ≠ k.val + d.val → C.coordinatesOver e x i k l = 0}
    zero_mem' := by simp
    add_mem' {x y} hx hy := fun i k l h => by
      rw [map_add, Pi.add_apply, Matrix.add_apply, hx i k l h, hy i k l h, zero_add]
    smul_mem' a x hx := fun i k l h => by
      rw [C.coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, hx i k l h, smul_zero] }

theorem upperSkewDegree_le (d : Fin n) : upperSkewDegree C e d ≤ V :=
  inf_le_left

theorem upperSkewDegree_zero_of_ne {d : Fin n} {x : R} (hx : x ∈ upperSkewDegree C e d)
    (i : K →+* ℂ) {k l : Fin n} (h : l.val ≠ k.val + d.val) :
    C.coordinatesOver e x i k l = 0 :=
  hx.2 i k l h

variable [Module.Finite ℚ A]
variable (hn : 0 < n) (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)

include hn he in
private theorem positionProjection_mem_degree (d : Fin n) (x : V) :
    matrixPositionProjection c f (fun k l => l.val = k.val + d.val) (x : R) ∈
      upperSkewDegree C e d := by
  have hrev (k l : Fin n) : k.rev.val = l.rev.val + d.val ↔ l.val = k.val + d.val := by
    have := k.isLt
    have := l.isLt
    simp only [Fin.val_rev]
    omega
  obtain ⟨hx, hskew⟩ := (mem_upperSkewTensor_iff C e).mp x.2
  refine ⟨(mem_upperSkewTensor_iff C e).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i k l h
    rw [C.coordinatesOver_matrixPositionProjection f he]
    by_cases hkl : l.val = k.val + d.val
    · rw [ite_eq_left hkl, hx i k l h]
    · rw [ite_eq_right hkl]
  · rw [← matrixPositionProjection_involution C hn f he _ hrev, hskew, map_neg]
  · intro i k l hkl
    rw [C.coordinatesOver_matrixPositionProjection f he, ite_eq_right hkl]

/-- The projection of a strict upper skew tensor to its given superdiagonal. -/
def upperSkewDegreeProjection (d : Fin n) : V →ₗ[S] upperSkewDegree C e d :=
  ((matrixPositionProjection c f (fun k l => l.val = k.val + d.val)).comp (V).subtype).codRestrict
    (upperSkewDegree C e d) (positionProjection_mem_degree C e hn f he d)

theorem coordinatesOver_upperSkewDegreeProjection (d : Fin n) (x : V)
    (i : K →+* ℂ) (k l : Fin n) :
    C.coordinatesOver e (upperSkewDegreeProjection C e hn f he d x : R) i k l =
      if l.val = k.val + d.val then C.coordinatesOver e (x : R) i k l else 0 := by
  change C.coordinatesOver e (matrixPositionProjection c f (fun k l => l.val = k.val + d.val)
    (x : R)) i k l = _
  rw [C.coordinatesOver_matrixPositionProjection f he]
  by_cases h : l.val = k.val + d.val <;> simp [h]

private def sumUpperSkewDegrees (y : ∀ d : Fin n, upperSkewDegree C e d) : V :=
  ∑ d, Submodule.inclusion (upperSkewDegree_le C e d) (y d)

omit [Module.Finite ℚ A] in
private theorem coordinatesOver_sumUpperSkewDegrees
    (y : ∀ d : Fin n, upperSkewDegree C e d) (i : K →+* ℂ) (k l : Fin n) :
    C.coordinatesOver e (sumUpperSkewDegrees C e y : R) i k l =
      ∑ d, C.coordinatesOver e (y d : R) i k l := by
  change C.coordinatesOver e ((V).subtype (∑ d, Submodule.inclusion
    (upperSkewDegree_le C e d) (y d))) i k l = _
  simp only [map_sum, Finset.sum_apply, Matrix.sum_apply]
  rfl

/-- The superdiagonal projections give a linear equivalence with the product of the
homogeneous strict upper skew spaces. -/
def upperSkewGrading : V ≃ₗ[S] (∀ d : Fin n, upperSkewDegree C e d) where
  toFun x d := upperSkewDegreeProjection C e hn f he d x
  invFun := sumUpperSkewDegrees C e
  left_inv x := by
    apply Subtype.ext
    apply C.coordinatesOver_injective e
    funext i
    ext k l
    rw [coordinatesOver_sumUpperSkewDegrees]
    simp only [coordinatesOver_upperSkewDegreeProjection]
    by_cases hkl : k.val ≤ l.val
    · let d : Fin n := ⟨l.val - k.val, by have := l.isLt; omega⟩
      have hd : l.val = k.val + d.val := by dsimp [d]; omega
      rw [Finset.sum_eq_single d]
      · rw [ite_eq_left hd]
      · intro j _ hj
        have hne : ¬ l.val = k.val + j.val := fun h =>
          hj (Fin.ext (by omega))
        rw [ite_eq_right hne]
      · simp
    · have hzero := ((mem_upperSkewTensor_iff C e).mp x.2).1 i k l (by omega)
      simp [hzero]
  right_inv y := by
    funext d
    apply Subtype.ext
    apply C.coordinatesOver_injective e
    funext i
    ext k l
    rw [coordinatesOver_upperSkewDegreeProjection, coordinatesOver_sumUpperSkewDegrees]
    by_cases hkl : l.val = k.val + d.val
    · rw [ite_eq_left hkl, Finset.sum_eq_single d]
      · intro j _ hj
        exact upperSkewDegree_zero_of_ne C e (y j).2 i fun h =>
          hj (Fin.ext (by omega))
      · simp
    · rw [ite_eq_right hkl, upperSkewDegree_zero_of_ne C e (y d).2 i hkl]
  map_add' x y := by
    funext d
    exact map_add (upperSkewDegreeProjection C e hn f he d) x y
  map_smul' a x := by
    funext d
    exact map_smul (upperSkewDegreeProjection C e hn f he d) a x

theorem upperSkewGrading_apply (x : V) (d : Fin n) :
    upperSkewGrading C e hn f he x d = upperSkewDegreeProjection C e hn f he d x :=
  rfl

/-- Agreement below a degree in the product coordinates is filtration congruence. -/
theorem upperSkewGrading_agree_iff (d : ℕ) (x y : V) :
    (∀ j : Fin n, j.val < d →
      upperSkewGrading C e hn f he x j = upperSkewGrading C e hn f he y j) ↔
      (x : R) - (y : R) ∈ upperTensorFiltration C e d := by
  constructor
  · intro h i k l hkl
    rw [map_sub, Pi.sub_apply, Matrix.sub_apply, sub_eq_zero]
    by_cases hle : k.val ≤ l.val
    · let j : Fin n := ⟨l.val - k.val, by have := l.isLt; omega⟩
      have hj : l.val = k.val + j.val := by dsimp [j]; omega
      have heq := congrArg (fun z : upperSkewDegree C e j => C.coordinatesOver e (z : R) i k l)
        (h j (by omega))
      change C.coordinatesOver e (upperSkewDegreeProjection C e hn f he j x : R) i k l =
        C.coordinatesOver e (upperSkewDegreeProjection C e hn f he j y : R) i k l at heq
      rwa [coordinatesOver_upperSkewDegreeProjection, coordinatesOver_upperSkewDegreeProjection,
        ite_eq_left hj, ite_eq_left hj] at heq
    · rw [((mem_upperSkewTensor_iff C e).mp x.2).1 i k l (by omega),
        ((mem_upperSkewTensor_iff C e).mp y.2).1 i k l (by omega)]
  · intro h j hj
    apply Subtype.ext
    apply C.coordinatesOver_injective e
    funext i
    ext k l
    rw [upperSkewGrading_apply, upperSkewGrading_apply,
      coordinatesOver_upperSkewDegreeProjection, coordinatesOver_upperSkewDegreeProjection]
    by_cases hkl : l.val = k.val + j.val
    · rw [ite_eq_left hkl, ite_eq_left hkl]
      have hzero := h i k l (by omega)
      rwa [map_sub, Pi.sub_apply, Matrix.sub_apply, sub_eq_zero] at hzero
    · rw [ite_eq_right hkl, ite_eq_right hkl]

end Langlands.Shimura.KottwitzLocal
