import Langlands.Representation.RealReductive.TwistedWeylJacobian

/-! # The determinant contribution of the split Cartan summand -/

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v

/-- In a block decomposition, suppose the second block is `1 - L`, where `L` preserves
a real bilinear form with anisotropic diagonal and has no fixed vectors. Its determinant is
positive and equals the determinant of `1 - L⁻¹`. At the dimension of the kernel of the
first block, the absolute characteristic coefficient factors by this positive determinant. -/
def LefschetzWeylDeterminantStatement : Prop :=
  ∀ (U : Type u) (V : Type v)
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : U →ₗ[ℝ] U) (L : V ≃ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V),
    (∀ x, B x x = 0 → x = 0) →
    (∀ x y, B (L x) (L y) = B x y) →
    (∀ x, L x = x → x = 0) →
    let D : V →ₗ[ℝ] V := LinearMap.id - L.toLinearMap
    let d := Module.finrank ℝ (LinearMap.ker A)
    0 < D.det ∧ D.det = (LinearMap.id - L.symm.toLinearMap).det ∧
      |(A.prodMap D).charpoly.coeff d| = |A.charpoly.coeff d| * D.det

end Langlands.RealReductive
