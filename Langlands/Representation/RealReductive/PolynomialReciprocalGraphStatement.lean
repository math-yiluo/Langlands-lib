import Langlands.Representation.RealReductive.PolynomialCoordinatesStatement
import Mathlib.Analysis.Calculus.ContDiff.Defs

open scoped Topology
set_option autoImplicit false

namespace Langlands.RealReductive

/-- A sequence of polynomial left multipliers, each evaluated at a new
argument determined by an affine functional of the preceding product. -/
structure ReciprocalSteps (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) where
  factor : Fin n → ℂ → A
  polynomial : ∀ i, HasPolynomialCoordinates (factor i)
  smooth : ∀ i t, ContDiffAt ℂ 1 (factor i) t
  read : Fin n → Module.Dual ℂ A
  offset : Fin n → ℂ
  reciprocal : Fin n → Bool

namespace ReciprocalSteps

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} (S : ReciprocalSteps A n)

/-- Partial product acting on the initial element by left multiplication. -/
noncomputable def op : ℕ → A × (Fin n → ℂ) → A
  | 0 => Prod.fst
  | k + 1 => if h : k < n then fun x => S.factor ⟨k, h⟩ (x.2 ⟨k, h⟩) * op k x else op k

/-- Parameters read just before each step. -/
noncomputable def param (x : A × (Fin n → ℂ)) (i : Fin n) : ℂ :=
  S.read i (S.op i.val x) + S.offset i

/-- The equations for each argument to equal the parameter or its reciprocal. -/
noncomputable def residual (x : A × (Fin n → ℂ)) (i : Fin n) : ℂ :=
  if S.reciprocal i then S.param x i * x.2 i - 1 else x.2 i - S.param x i

end ReciprocalSteps

/-- Polynomial equations, local complex smooth sections, and propagation
of first variations when a parameter has zero derivative. -/
def PolynomialReciprocalGraphStatement (A : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] : Prop :=
  ∀ (n : ℕ) (S : ReciprocalSteps A n),
    HasPolynomialCoordinates S.residual ∧ HasPolynomialCoordinates S.param ∧
    ∀ x : A × (Fin n → ℂ), S.residual x = 0 →
      ContDiffAt ℂ 1 S.residual x ∧ ContDiffAt ℂ 1 S.param x ∧
      (∃ a : A → Fin n → ℂ, a x.1 = x.2 ∧ ContDiffAt ℂ 1 a x.1 ∧
        ∀ᶠ T in 𝓝 x.1, S.residual (T, a T) = 0) ∧
      ∀ v, fderiv ℂ S.residual x v = 0 →
        (v.1 = 0 → v.2 = 0) ∧ fderiv ℂ (S.op 0) x v = v.1 ∧
        ∀ i : Fin n, fderiv ℂ S.param x v i = S.read i (fderiv ℂ (S.op i.val) x v) ∧
          (fderiv ℂ S.param x v i = 0 → fderiv ℂ (S.op (i.val + 1)) x v =
            S.factor i (x.2 i) * fderiv ℂ (S.op i.val) x v)

end Langlands.RealReductive
