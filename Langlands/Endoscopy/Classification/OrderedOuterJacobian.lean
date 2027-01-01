import Langlands.BaseChange.WeylHaarScaling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Root and commutator on the outer component of the split line Levi -/

noncomputable section
namespace Langlands.Endoscopy.Classification.OuterLine
open Matrix MeasureTheory Langlands.BaseChange
open scoped NNReal ENNReal
universe u

variable {F : Type u} [Field F]

/-- The upper radical in the Witt basis with antidiagonal Gram matrix. -/
def radical (x : Fin 2 → F) : Matrix (Fin 4) (Fin 4) F :=
  !![1,-x 1,-x 0,-x 0 * x 1; 0,1,0,x 0; 0,0,1,x 1; 0,0,0,1]

/-- Conjugation by the line parameter `a` and the plane reflection of parameter `u`. -/
def actionMatrix (a u : Fˣ) : Matrix (Fin 2) (Fin 2) F :=
  !![0, (a : F) * (u : F); (a : F) * (u : F)⁻¹, 0]

/-- Right radical coordinate in the conjugate of the Levi point. -/
def changeMatrix (a u : Fˣ) : Matrix (Fin 2) (Fin 2) F :=
  1 - actionMatrix a⁻¹ u

/-- Coordinate change on the actual upper radical, with a single Haar measure
for all parameters. The opposite radical uses the transposed coordinates. -/
def UnipotentChangeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure (Fin 2 → F)) [μ.IsAddHaarMeasure] (a u : Fˣ), (a : F)^2 ≠ 1 →
    let J : Matrix (Fin 4) (Fin 4) F := !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]
    let γ : Matrix (Fin 4) (Fin 4) F :=
      !![(a : F),0,0,0; 0,0,(u : F),0; 0,((u⁻¹ : Fˣ) : F),0,0; 0,0,0,((a⁻¹ : Fˣ) : F)]
    let A := actionMatrix a u
    let A' := actionMatrix a⁻¹ u⁻¹
    let B := changeMatrix a u
    let r := residueAbsoluteNNReal F a
    let j := residueAbsoluteNNReal F (1 - ((a : F)⁻¹)^2)
    Function.Injective (radical (F := F)) ∧
    (∀ x y : Fin 2 → F, radical x * radical y = radical (x + y)) ∧
    (∀ x : Fin 2 → F, (radical x)ᵀ * J * radical x = J) ∧
    (∀ (p q z : F) (x : Fin 2 → F),
      let g := !![1,p,q,z; 0,1,0,x 0; 0,0,1,x 1; 0,0,0,1]
      gᵀ * J * g = J → g = radical x) ∧
    (∀ x, γ * radical x = radical (A *ᵥ x) * γ) ∧
    (∀ x, γ * (radical x)ᵀ = (radical (A' *ᵥ x))ᵀ * γ) ∧
    (∀ x, radical (-x) * γ * radical x = γ * radical (B *ᵥ x)) ∧
    0 < r ∧ 0 < j ∧
    μ.map A.mulVec = ((↑(r ^ 2) : ℝ≥0∞)⁻¹) • μ ∧
    μ.map B.mulVec = ((j : ℝ≥0∞)⁻¹) • μ ∧
    (r * j)^2 = residueAbsoluteNNReal F ((1 - A).det * (1 - A').det)

end Langlands.Endoscopy.Classification.OuterLine
