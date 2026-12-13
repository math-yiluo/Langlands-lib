import Langlands.Representation.RealReductive.SphericalXiDiscriminant

open Module

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The spherical function absorbs the square root of the modulus of any
affine determinant in the adjoint matrix with compact coefficient sets. -/
def SphericalXiAdjointDeterminantStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ (d : R.IwasawaCoordinates) (ι : Type w) [Fintype ι] [DecidableEq ι]
    (a : Basis ι ℝ R.lieAlgebra) (S : Set (Matrix ι ι ℂ)), IsCompact S →
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ (g : G), g ∈ R.zeroGroup →
      ∀ U ∈ S, ∀ V ∈ S,
        let M := (LinearMap.toMatrix a a (R.adjoint g).toLinearMap).map Complex.ofReal
        Real.sqrt ‖(U + V * M).det‖ * RealReductiveGroup.sphericalXi d g ≤
          C * (1 + R.cartanLength g) ^ b

end Langlands.RealReductive
