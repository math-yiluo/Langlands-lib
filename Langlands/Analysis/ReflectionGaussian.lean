import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Directional differentiation of a quadratic exponential in root directions -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

universe u

/-- Ordered representatives of the normal lines of a finite arrangement,
closed up to sign under each of its reflections. -/
def IsReflectionList {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : LinearMap.BilinForm ℝ E) (L : List E) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ≠ 0) ∧
  (∀ v ∈ L, ∀ w ∈ L, ∀ t : ℝ, w = t • v → w = v) ∧
  ∀ v ∈ L, ∀ w ∈ L,
    let w' := w - (2 / B v v * B w v) • v
    w' ∈ L ∨ -w' ∈ L

/-- The constant coefficient differential operator indexed by a list of vectors. -/
def directionWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : List E) (f : E → ℂ) : E → ℂ :=
  L.foldr (fun v g x => lineDeriv ℝ g x v) f

/-- Differentiating a quadratic exponential in the directions of a reflection
arrangement produces the product of the linear forms, with no lower terms. -/
def ReflectionGaussianStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E), B.IsSymm → (∀ v, v ≠ 0 → 0 < B v v) →
  ∀ L : List E, IsReflectionList B L → ∀ (z : ℂ) (x : E),
    directionWord L (fun y => Complex.exp (z * (B y y : ℂ))) x =
      (2 * z) ^ L.length * (L.map fun v => (B v x : ℂ)).prod * Complex.exp (z * (B x x : ℂ))

end Langlands.Analysis
