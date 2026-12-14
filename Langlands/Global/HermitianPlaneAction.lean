import Langlands.Shimura.Unitary.RationalTrace
import Langlands.Shimura.Unitary.Involution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The determinant of the hyperbolic plane action -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Langlands.Algebra
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

section ScalarExtension
variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]
    [Module.Finite K B] [IsSimpleRing B] (R : Type*) [CommRing R] [Algebra K R]

local notation "D" => (R ⊗[K] B)

/-- The two regular representations have the same determinant after
scalar extension, by adjointness for the extended trace form. -/
theorem det_mulRight_eq_mulLeft (x : D) :
    LinearMap.det (LinearMap.mulRight R x) = LinearMap.det (LinearMap.mulLeft R x) := by
  let b := Module.finBasis K B
  let β := b.baseChange R
  let t := regularTraceForm R D
  let J := t.toMatrix β
  let J₀ := (regularTraceForm K B).toMatrix b
  have hJ : J = J₀.map (algebraMap K R) := by
    ext i j
    change (regularTraceForm R D).toMatrix β i j =
      algebraMap K R ((regularTraceForm K B).toMatrix b i j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
      regularTraceForm_apply, regularTraceForm_apply, Module.Basis.baseChange_apply,
      Module.Basis.baseChange_apply, _root_.Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, regularTrace_one_tmul]
  have hJdet : IsUnit J.det := by
    rw [hJ]
    change IsUnit (((algebraMap K R).mapMatrix J₀).det)
    rw [← RingHom.map_det (algebraMap K R)]
    exact (isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
      (regularTraceForm_nondegenerate K B))).map (algebraMap K R)
  have h : t.compLeft (LinearMap.mulRight R x) =
      t.compRight (LinearMap.mulLeft R x) := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    change regularTrace R D (y * x * z) = regularTrace R D (y * (x * z))
    rw [mul_assoc]
  have hdet := congrArg (fun f : LinearMap.BilinForm R D => (f.toMatrix β).det) h
  rw [LinearMap.BilinForm.toMatrix_compLeft, LinearMap.BilinForm.toMatrix_compRight,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
    LinearMap.det_toMatrix, mul_comm ((t.toMatrix β).det)] at hdet
  exact hJdet.mul_left_injective hdet
end ScalarExtension

section Plane
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (τ : AlgebraInvolution R A)

/-- Left multiplication and inverse adjoint multiplication on the plane. -/
def planeAction (g : Aˣ) : (A × A) →ₗ[R] (A × A) :=
  (LinearMap.mulLeft R (g : A)).prodMap (LinearMap.mulLeft R (↑(τ.units g)⁻¹ : A))

theorem planeAction_apply (g : Aˣ) (y z : A) :
    planeAction τ g (y,z) = ((g : A) * y, (↑(τ.units g)⁻¹ : A) * z) := rfl

theorem planeAction_preserves_product (g : Aˣ) (y z : A) :
    τ (planeAction τ g (y,z)).1 * (planeAction τ g (y,z)).2 = τ y * z := by
  rw [planeAction_apply]
  change τ ((g : A) * y) * ((↑(τ.units g)⁻¹ : A) * z) = _
  rw [τ.apply_mul, ← τ.units_val, mul_assoc, ← mul_assoc (↑(τ.units g) : A),
    Units.mul_inv, one_mul]

variable [Module.Free R A] [Module.Finite R A]

theorem det_planeAction (h : ∀ x : A, LinearMap.det (LinearMap.mulRight R x) =
    LinearMap.det (LinearMap.mulLeft R x)) (g : Aˣ) : LinearMap.det (planeAction τ g) = 1 := by
  have he : LinearMap.mulLeft R (↑(τ.units g)⁻¹ : A) =
      τ.linear.comp ((LinearMap.mulRight R (↑g⁻¹ : A)).comp τ.linear) := by
    ext x
    change (↑(τ.units g)⁻¹ : A) * x = τ (τ x * (↑g⁻¹ : A))
    rw [← τ.units_inv, τ.units_val, τ.apply_mul, τ.apply_apply]
  have he' : τ.linear.comp τ.linear = LinearMap.id := LinearMap.ext (fun x => τ.apply_apply x)
  have hm : (LinearMap.mulLeft R (g : A)).comp (LinearMap.mulLeft R (↑g⁻¹ : A)) = LinearMap.id := by
    ext x
    simp [← mul_assoc]
  rw [planeAction, LinearMap.det_prodMap, he, LinearMap.det_comp, LinearMap.det_comp, h]
  calc
    _ = LinearMap.det ((LinearMap.mulLeft R (g : A)).comp (LinearMap.mulLeft R (↑g⁻¹ : A))) *
        LinearMap.det (τ.linear.comp τ.linear) := by
      rw [LinearMap.det_comp, LinearMap.det_comp, mul_left_comm (LinearMap.det τ.linear), mul_assoc]
    _ = 1 := by rw [hm, he', LinearMap.det_id, one_mul]

end Plane

section Real
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (τ : AlgebraInvolution ℝ A)

theorem measurePreserving_planeAction (h : ∀ x : A, LinearMap.det (LinearMap.mulRight ℝ x) =
    LinearMap.det (LinearMap.mulLeft ℝ x)) (g : Aˣ) (μ : Measure (A × A)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (planeAction τ g) μ μ := by
  have hd := det_planeAction τ h g
  refine ⟨(planeAction τ g).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [map_linearMap_addHaar_eq_smul_addHaar μ (by rw [hd]; exact one_ne_zero), hd]
  simp

end Real
end Langlands.Global.WeilSiegel
