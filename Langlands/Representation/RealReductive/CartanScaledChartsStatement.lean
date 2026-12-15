import Langlands.Representation.RealReductive.PolynomialChartFamilyStatement
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.CartanSubgroupPolar

open Module
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

/-- Finite polynomial charts with a scaled determinant estimate on the regular
conjugates of a fixed theta-stable Cartan of the norm-one group. -/
def CartanScaledChartsStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ (h : R.IsInnerType) (d : R.IwasawaCoordinates),
    let R₀ := R.zeroReductive h
    ∀ (m : ℕ) (a : Basis (Fin m) ℝ R₀.lieAlgebra) (t : LieSubalgebra ℝ R₀.lieAlgebra),
      R₀.IsThetaStableCartan t →
      ∃ (r : ℕ) (Z : Fin r → PolynomialMatrixChart A m) (D b : ℕ) (C : ℝ), 0 < C ∧
        ∀ (n : ℕ) (g : R.zeroGroup), R.cartanLength (g : G) < n + 1 →
          ∀ (y : R₀.cartanSubgroup t) (x : R.zeroGroup),
            R₀.IsRegular ((y : R₀.zeroGroup) : R.zeroGroup) →
            g = x * ((y : R₀.zeroGroup) : R.zeroGroup) * x⁻¹ →
            ∃ (i : Fin r) (z : Fin m → ℂ) (J : ℂ) (s : Fin m → ℝ),
              (Z i).Realizes (fun w => (R₀.toUnits (g * R₀.prodExpG a w)).val) z J ∧
              (∀ j, 0 < s j) ∧ (∀ j, |Real.log (s j)| ≤ D * (n + 1 : ℝ)) ∧
              (∀ j, ‖z j‖ ≤ s j) ∧
              RealReductiveGroup.sphericalXi d (g : G) * (∏ j, s j) <
                C * (n + 1 : ℝ) ^ b * ‖J‖ * Real.sqrt |R.weylDiscriminant (g : G)|

end Langlands.RealReductive
