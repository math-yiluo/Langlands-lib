import Langlands.Representation.RealReductive.CartanGalleryProductStatement
import Langlands.Representation.RealReductive.PolynomialCoordinatesStatement
import Langlands.Representation.RealReductive.AdjointEndNormed
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Module Topology Langlands.RealReductive.AdjointEnd
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- The polynomial graph of the arguments of a fixed gallery branch, with the
complex-linear parameter variation and its positive root determinant. -/
def CartanGalleryGraphStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ (h : LieSubalgebra ℝ R.lieAlgebra) (B : R.CartanRootFrame h)
    (f : Dual ℝ (h →ₗ[ℝ] ℂ)) (W : B.Gallery f) (r : Fin W.n → Bool),
    let L := R.complexLieAlgebra
    let E := Module.End ℂ L
    let Y := Fin W.n → ℂ
    ∃ p q : E × Y → Y, HasPolynomialCoordinates p ∧ HasPolynomialCoordinates q ∧
      ∀ (T : E) (D : W.Run T), D.branch = r →
        let x := (T, D.arg)
        q x = D.param ∧
        (∃ a : E → Y, a T = D.arg ∧ ContDiffAt ℝ 1 a T ∧ ∀ᶠ U in 𝓝 T, p (U, a U) = 0) ∧
        ∃ J : E →ₗ[ℂ] Y,
          (∀ v, fderiv ℝ p x v = 0 → (v.1 = 0 → v.2 = 0) ∧ fderiv ℝ q x v = J v.1) ∧
          let M := Matrix.of fun i j => J (T * LieAlgebra.ad ℂ L (B.b (W.order j).val)) i
          M.det = ∏ i, D.diag i ∧ M.det ≠ 0 ∧
            ‖B.positiveMinor (W.chamber W.n) (D.op W.n)‖ * ‖M.det‖ ^ 2 =
              ‖B.positiveMinor f T‖ * (∏ i, max 1 ‖D.param i‖) ^ 2

end Langlands.RealReductive
