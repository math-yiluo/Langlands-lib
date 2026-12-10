import Langlands.Representation.RealReductive.SphericalFunction

/-! # The polynomial upper bound for `Ξ` on a closed positive chamber -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

/-- The sharp exponential upper bound with a polynomial factor for the elementary
spherical function. The positive restricted roots describe the closed chamber. -/
def SphericalXiChamberPolynomialBoundStatement : Prop :=
  ∀ {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)))
    (α : Fin n → Module.Dual ℝ d.split),
    (∀ i, 0 < α i d.direction) →
    (∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra)) →
    ∃ (C : ℝ) (degree : ℕ), 0 < C ∧
      ∀ H : d.split, (∀ i, 0 ≤ α i H) →
        sphericalXi d (R.exp (H : R.lieAlgebra)) ≤
          C * Real.exp (-d.rho H) * (1 + R.cartanLength (R.exp (H : R.lieAlgebra))) ^ degree

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
