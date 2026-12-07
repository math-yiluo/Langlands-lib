import Langlands.Representation.Archimedean.HaarMatrixCoefficientZeroSet
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The subalgebra of finite-dimensional matrix coefficients -/

noncomputable section

open MeasureTheory Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

universe u v

variable {G : Type v} [Group G]

/-- A function is a finite-dimensional coefficient if it is obtained by applying a linear
functional to one orbit map of a finite-dimensional real representation. -/
def IsFiniteDimensionalCoefficient (f : G → ℝ) : Prop :=
  ∃ (V : Type u) (add : AddCommGroup V),
    letI := add
    ∃ scalar : Module ℝ V,
      letI := scalar
      ∃ (_ : FiniteDimensional ℝ V) (ρ : Representation ℝ G V) (v : V)
        (ℓ : V →ₗ[ℝ] ℝ), f = fun g => ℓ (ρ g v)

theorem isFiniteDimensionalCoefficient_coefficient {V : Type u}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) (v : V) (ℓ : V →ₗ[ℝ] ℝ) :
    IsFiniteDimensionalCoefficient.{u} (fun g => ℓ (ρ g v)) :=
  ⟨V, inferInstance, inferInstance, inferInstance, ρ, v, ℓ, rfl⟩

/-- The pointwise algebra operations on coefficient functions come from the trivial
representation, products, and tensor products. -/
def finiteDimensionalCoefficientAlgebra (G : Type v) [Group G] : Subalgebra ℝ (G → ℝ) where
  carrier := {f | IsFiniteDimensionalCoefficient.{u} f}
  algebraMap_mem' c := by
    let e : ULift.{u} ℝ ≃ₗ[ℝ] ℝ := ULift.moduleEquiv
    let : FiniteDimensional ℝ (ULift.{u} ℝ) := e.symm.finiteDimensional
    have h : IsFiniteDimensionalCoefficient.{u} (fun _ : G => c * 1) :=
      isFiniteDimensionalCoefficient_coefficient
      (Representation.trivial ℝ G (ULift.{u} ℝ)) (ULift.up 1) (c • e.toLinearMap)
    change IsFiniteDimensionalCoefficient.{u} (algebraMap ℝ (G → ℝ) c)
    convert h using 1
    ext g
    simp
  add_mem' := by
    rintro f h ⟨V, aV, mV, dV, ρV, v, ℓV, rfl⟩ ⟨W, aW, mW, dW, ρW, w, ℓW, rfl⟩
    let := aV
    let := mV
    let := dV
    let := aW
    let := mW
    let := dW
    refine ⟨V × W, inferInstance, inferInstance, inferInstance, ρV.prod ρW, (v, w),
      (ℓV.comp (LinearMap.fst ℝ V W)) + (ℓW.comp (LinearMap.snd ℝ V W)), ?_⟩
    rfl
  mul_mem' := by
    rintro f h ⟨V, aV, mV, dV, ρV, v, ℓV, rfl⟩ ⟨W, aW, mW, dW, ρW, w, ℓW, rfl⟩
    let := aV
    let := mV
    let := dV
    let := aW
    let := mW
    let := dW
    let : FiniteDimensional ℝ (V ⊗[ℝ] W) :=
      Module.Finite.of_basis ((Module.finBasis ℝ V).tensorProduct (Module.finBasis ℝ W))
    refine ⟨V ⊗[ℝ] W, inferInstance, inferInstance, inferInstance, ρV.tprod ρW, v ⊗ₜ[ℝ] w,
      (TensorProduct.lid ℝ ℝ).toLinearMap.comp (TensorProduct.map ℓV ℓW), ?_⟩
    ext g
    simp [Pi.mul_apply, smul_eq_mul]

/-- A polynomial evaluated at finite-dimensional coefficients is a finite-dimensional
coefficient. -/
theorem isFiniteDimensionalCoefficient_eval {σ : Type*} (x : σ → G → ℝ)
    (hx : ∀ i, IsFiniteDimensionalCoefficient.{u} (x i)) (p : MvPolynomial σ ℝ) :
    IsFiniteDimensionalCoefficient.{u} (fun g => MvPolynomial.eval (fun i => x i g) p) := by
  let A := finiteDimensionalCoefficientAlgebra.{u} G
  change (fun g => MvPolynomial.eval (fun i => x i g) p) ∈ A
  induction p using MvPolynomial.induction_on with
  | C c =>
    convert A.algebraMap_mem c using 1
    ext g
    simp
  | add p q hp hq =>
    convert A.add_mem hp hq using 1
    ext g
    simp
  | mul_X p i hp =>
    convert A.mul_mem hp (hx i) using 1
    ext g
    simp

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A continuous finite-dimensional coefficient which is nonzero somewhere on a component
has a Haar-null zero locus on that component. -/
theorem IsFiniteDimensionalCoefficient.measure_zero_on_connectedComponent
    {f : G → ℝ} (hf : IsFiniteDimensionalCoefficient.{u} f) (hc : Continuous f)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular] {a b : G}
    (hb : b ∈ connectedComponent a) (hnz : f b ≠ 0) :
    μ {g | g ∈ connectedComponent a ∧ f g = 0} = 0 := by
  obtain ⟨V, aV, mV, dV, ρ, v, ℓ, rfl⟩ := hf
  let := aV
  let := mV
  let := dV
  exact measure_zero_matrixCoefficient_on_connectedComponent μ ρ v ℓ hc hb hnz

end Langlands.Archimedean
