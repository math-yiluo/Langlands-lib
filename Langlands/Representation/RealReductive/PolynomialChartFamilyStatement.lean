import Langlands.Representation.RealReductive.PolynomialCoordinatesStatement
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Module Topology
set_option autoImplicit false
namespace Langlands.RealReductive

universe u

/-- A polynomial system with an ambient matrix projection and complex coordinates. -/
structure PolynomialMatrixChart (A : Type u) [AddCommGroup A] [Module ℝ A] (d : ℕ) where
  E : Type u
  F : Type
  [normE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  [finE : FiniteDimensional ℝ E]
  [normF : NormedAddCommGroup F]
  [spaceF : NormedSpace ℝ F]
  [finF : FiniteDimensional ℝ F]
  π : E →ₗ[ℝ] A
  p : E → F
  q : E → Fin d → ℂ
  polyP : HasPolynomialCoordinates p
  polyQ : HasPolynomialCoordinates q

namespace PolynomialMatrixChart
attribute [instance] normE spaceE finE normF spaceF finF

/-- A local lift of a matrix family with given coordinate values and complex
Jacobian determinant. The equations cut out the tangent of the lift at zero. -/
def Realizes {A : Type u} [AddCommGroup A] [Module ℝ A] {d : ℕ}
    (C : PolynomialMatrixChart A d) (x : (Fin d → ℝ) → A) (z : Fin d → ℂ) (D : ℂ) : Prop :=
  ∃ u : (Fin d → ℝ) → C.E, ContDiffAt ℝ 1 u 0 ∧
    (∀ᶠ t in 𝓝 0, C.π (u t) = x t ∧ C.p (u t) = 0) ∧
    (∀ v, fderiv ℝ C.p (u 0) v = 0 → ∃ w, fderiv ℝ u 0 w = v) ∧
    C.q (u 0) = z ∧
    (Matrix.of fun i j => fderiv ℝ C.q (u 0) (fderiv ℝ u 0 (Pi.single j 1)) i).det = D

end PolynomialMatrixChart

/-- A finite family of polynomial systems can use a common ambient space and
a common polynomial map, with equations and coordinates selected linearly. -/
def PolynomialChartFamilyStatement (A : Type u) [AddCommGroup A] [Module ℝ A]
    (d : ℕ) (ι : Type) [Fintype ι] : Prop :=
  ∀ C : ι → PolynomialMatrixChart A d,
    ∃ (E F : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (p : E → F) (π : E → A) (U : ι → F →ₗ[ℝ] F) (q : ι → F →ₗ[ℝ] (Fin d → ℂ)),
      HasPolynomialCoordinates p ∧ ∀ i x z D, (C i).Realizes x z D →
        ∃ u : (Fin d → ℝ) → E, ContDiffAt ℝ 1 u 0 ∧
          (∀ᶠ t in 𝓝 0, π (u t) = x t ∧ U i (p (u t)) = 0) ∧
          (∀ v, U i (fderiv ℝ p (u 0) v) = 0 → ∃ w, fderiv ℝ u 0 w = v) ∧
          q i (p (u 0)) = z ∧
          (Matrix.of fun j l => q i (fderiv ℝ p (u 0) (fderiv ℝ u 0 (Pi.single l 1))) j).det = D

end Langlands.RealReductive
