import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # The two growth conditions in archimedean Paley–Wiener theory -/

noncomputable section

open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

/-- The complexified Euclidean dual in real orthonormal coordinates. -/
abbrev Parameter (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Real projection, with values in the real form inside the complexification. -/
def realPart {n : ℕ} (w : Parameter n) : Parameter n :=
  WithLp.toLp 2 fun j => ((w j).re : ℂ)

/-- Reciprocal of the majorant in MW IV.1.3 (1), omitting the constant. -/
def weight {n : ℕ} (r : ℝ) (d : ℝ≥0) (N : ℕ) (w : Parameter n) : ℝ :=
  (1 + (d : ℝ) + ‖w‖) ^ N * Real.exp (-(r * ‖realPart w‖))

/-- MW IV.1.3 (2) at degree `N`. The bound here is for one function. -/
def SliceBound {n : ℕ} (r : ℝ) (N : ℕ) (f : Parameter n → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ w, weight r 0 N w * ‖f w‖ ≤ A

/-- The imaginary-axis estimate propagates with the same degree, constant and radius. -/
def ImaginaryAxisBoundStatement : Prop :=
  ∀ (n : ℕ) (r : ℝ) (_ : 0 < r) (d : ℝ≥0) (N : ℕ) (f : Parameter n → ℂ)
    (_ : Differentiable ℂ f) (_ : SliceBound r N f) (C : ℝ),
    (∀ w, realPart w = 0 → (1 + (d : ℝ) + ‖w‖) ^ N * ‖f w‖ ≤ C) →
    ∀ w, weight r d N w * ‖f w‖ ≤ C

/-- MW IV.1.3. The upper bound on dimensions is common to all indices. -/
structure Data (E : Type*) where
  dim : E → ℕ
  maxDim : ℕ
  dim_le : ∀ e, dim e ≤ maxDim
  size : E → ℝ≥0

namespace Data

variable {E : Type*} (P : Data E)

/-- The space of unrestricted families. -/
abbrev Family := ∀ e, Parameter (P.dim e) → ℂ

/-- Entire slices and the uniform full-space estimate of MW IV.1.3 (1). -/
def Full (r : ℝ) (f : P.Family) : Prop :=
  (∀ e, Differentiable ℂ (f e)) ∧
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ e w, weight r (P.size e) N w * ‖f e w‖ ≤ C

/-- Entire slices with individual estimates (2) and uniform imaginary estimates (3). -/
def OnAxis (r : ℝ) (f : P.Family) : Prop :=
  (∀ e, Differentiable ℂ (f e)) ∧
  (∀ (N : ℕ) e, SliceBound r N (f e)) ∧
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ e w, realPart w = 0 →
    (1 + (P.size e : ℝ) + ‖w‖) ^ N * ‖f e w‖ ≤ C

end Data

end Langlands.Endoscopy.Archimedean.PW
