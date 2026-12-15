import Langlands.Representation.RealReductive.CartanGalleryProductStatement
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame.Gallery.Run

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {B : R.CartanRootFrame h} {f : Module.Dual ℝ (h →ₗ[ℝ] ℂ)} {W : B.Gallery f}
  {T : Module.End ℂ R.complexLieAlgebra} (D : W.Run T)

/-- The diagonal and determinant identities for the positive root directions.
The propagation condition only concerns variations for which the current
root parameter has zero derivative. -/
def HasRootJacobian : Prop :=
  ∀ (V : ℕ → Fin W.n → Module.End ℂ R.complexLieAlgebra) (J : Matrix (Fin W.n) (Fin W.n) ℂ),
    (∀ j, V 0 j = T * LieAlgebra.ad ℂ R.complexLieAlgebra (B.b (W.order j).val)) →
    (∀ i j, J i j = -(B.b.repr (V i.val j (W.triple i).H) (W.order i).val) / 2) →
    (∀ i j, J i j = 0 → V (i.val + 1) j =
      (W.triple i).multiplier (D.branch i) (D.arg i) * V i.val j) →
    J.IsLowerTriangular ∧ (∀ i, J i i = D.diag i) ∧ J.det = ∏ i, D.diag i ∧
      J.det ≠ 0 ∧ ‖B.positiveMinor (W.chamber W.n) (D.op W.n)‖ * ‖J.det‖ ^ 2 =
        ‖B.positiveMinor f T‖ * (∏ i, max 1 ‖D.param i‖) ^ 2

end RealReductiveGroup.CartanRootFrame.Gallery.Run

/-- The variation matrix of the gallery parameters in the initial positive
root directions is triangular with prescribed determinant. -/
def CartanGalleryJacobianStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ (h : LieSubalgebra ℝ R.lieAlgebra) (B : R.CartanRootFrame h)
    (f : Module.Dual ℝ (h →ₗ[ℝ] ℂ)) (W : B.Gallery f) (T : Module.End ℂ R.complexLieAlgebra)
    (D : W.Run T), D.HasRootJacobian

end Langlands.RealReductive
