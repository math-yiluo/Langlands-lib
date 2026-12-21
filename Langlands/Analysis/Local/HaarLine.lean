import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # The complex line carried by Haar measure -/

noncomputable section
namespace Langlands.HaarLine

open MeasureTheory MeasureTheory.Measure
open scoped NNReal TensorProduct

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- All positive Haar normalizations. -/
abbrev Normalization (G : Type u) [Group G] [TopologicalSpace G] [MeasurableSpace G] :=
  {μ : Measure G // μ.IsHaarMeasure}

/-- Complex coordinate of `ν` relative to `μ`. -/
def ratio (ν μ : Measure G) [ν.IsHaarMeasure] [μ.IsHaarMeasure] : ℂ :=
  ((haarScalarFactor ν μ : ℝ) : ℂ)

/-- Families giving the same vector in each Haar coordinate. -/
def compatible (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] : Submodule ℂ (Normalization G → ℂ) where
  carrier := {f | ∀ ν μ : Normalization G,
    f μ = f ν * @ratio G _ _ _ _ _ ν.val μ.val ν.property μ.property}
  zero_mem' := by intro ν μ; simp
  add_mem' := by intro f g hf hg ν μ; simp only [Pi.add_apply, hf ν μ, hg ν μ, add_mul]
  smul_mem' := by intro c f hf ν μ; simp only [Pi.smul_apply, hf ν μ, smul_eq_mul, mul_assoc]

/-- The complex Haar line, with no choice of a base measure. -/
abbrev Mes (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] := ↥(compatible G)

variable (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure]

/-- A Haar normalization as a vector. -/
def vector : Mes G :=
  ⟨fun ρ => @ratio G _ _ _ _ _ μ ρ.val _ ρ.property, by
    intro ρ σ
    let := ρ.property
    let := σ.property
    simp only [ratio, haarScalarFactor_eq_mul μ ρ.val σ.val, NNReal.coe_mul, Complex.ofReal_mul]⟩

/-- Coordinates relative to a positive Haar measure. -/
def coord : Mes G ≃ₗ[ℂ] ℂ where
  toFun x := x.val ⟨μ, inferInstance⟩
  invFun z := z • vector μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    funext ρ
    exact (x.property ⟨μ, inferInstance⟩ ρ).symm
  right_inv z := by
    change z * ratio μ μ = z
    simp [ratio]

@[simp] theorem coord_vector : coord μ (vector ν) = ratio ν μ := rfl

@[simp] theorem ratio_self : ratio μ μ = 1 := by simp [ratio]

theorem expand (x : Mes G) : coord μ x • vector μ = x :=
  (coord μ).symm_apply_apply x

/-- The complex dual Haar line. -/
abbrev DualMes (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] := Module.Dual ℂ (Mes G)

/-- Functional taking value one on `μ`. -/
def covector : DualMes G := (coord μ).toLinearMap

/-- Evaluation at the Haar vector gives the dual coordinate. -/
def dualCoord : DualMes G ≃ₗ[ℂ] ℂ where
  toFun D := D (vector μ)
  invFun z := z • covector μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := by
    apply LinearMap.ext
    intro x
    change D (vector μ) * coord μ x = D x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, expand]
  right_inv z := by
    change z * coord μ (vector μ) = z
    simp

section Tensor

variable (V : Type v) [AddCommGroup V] [Module ℂ V]
  (D : Type w) [AddCommGroup D] [Module ℂ D]

/-- Test space with the Haar line in a chosen coordinate. -/
def testCoord : V ⊗[ℂ] Mes G ≃ₗ[ℂ] V :=
  (TensorProduct.congr (LinearEquiv.refl ℂ V) (coord μ)).trans (TensorProduct.rid ℂ V)

/-- Distribution space with the dual Haar line in a chosen coordinate. -/
def distCoord : D ⊗[ℂ] DualMes G ≃ₗ[ℂ] D :=
  (TensorProduct.congr (LinearEquiv.refl ℂ D) (dualCoord μ)).trans (TensorProduct.rid ℂ D)

variable {V D}

/-- Contraction in a Haar coordinate, for any linear realization of distributions on tests. -/
def pairing (L : D →ₗ[ℂ] Module.Dual ℂ V) :
    D ⊗[ℂ] DualMes G →ₗ[ℂ] Module.Dual ℂ (V ⊗[ℂ] Mes G) :=
  (testCoord μ V).toLinearMap.dualMap.comp (L.comp (distCoord μ D).toLinearMap)

end Tensor

/-- Dimension, changes of Haar coordinates and cancellation in the tensor pairing. -/
def CoordinatesStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure],
    Module.finrank ℂ (Mes G) = 1 ∧ Module.finrank ℂ (DualMes G) = 1 ∧
    vector μ ≠ 0 ∧ covector μ (vector μ) = 1 ∧ ratio ν μ ≠ 0 ∧
    vector ν = ratio ν μ • vector μ ∧
    (∀ x : Mes G, coord ν x = (ratio ν μ)⁻¹ * coord μ x) ∧
    (∀ φ : DualMes G, dualCoord ν φ = ratio ν μ * dualCoord μ φ) ∧
    (∀ φ : DualMes G, ∀ x : Mes G, φ x = dualCoord μ φ * coord μ x) ∧
    ∀ (V : Type v) [AddCommGroup V] [Module ℂ V]
      (D : Type w) [AddCommGroup D] [Module ℂ D] (L : D →ₗ[ℂ] Module.Dual ℂ V),
      (∀ t, testCoord ν V t = (ratio ν μ)⁻¹ • testCoord μ V t) ∧
      (∀ d, distCoord ν D d = ratio ν μ • distCoord μ D d) ∧
      pairing ν L = pairing μ L ∧
      ∀ (d : D) (φ : DualMes G) (f : V) (x : Mes G),
        pairing μ L (d ⊗ₜ[ℂ] φ) (f ⊗ₜ[ℂ] x) = φ x * L d f

end Langlands.HaarLine
