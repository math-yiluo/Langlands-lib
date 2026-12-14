import Langlands.Representation.RealReductive.InnerType
import Langlands.LinearAlgebra.WeightedBasisLie

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Polynomial and triangular properties of the adjoint exponential on a
strictly positive weight subspace. -/
def PositiveAdjointExpStatement (L : Type u) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (ι : Type v) [Fintype ι] : Prop :=
  ∀ (b : Basis ι ℂ L) (w : ι → ℝ), IsGradedBracket b w →
  ∀ X ∈ Fgt b w 0,
    let D := LieAlgebra.ad ℂ L X
    let T := expAd L X
    D ^ Fintype.card ι = 0 ∧
    T = ∑ n ∈ Finset.range (Fintype.card ι + 1), (n.factorial : ℂ)⁻¹ • D ^ n ∧
    (∀ (S : Submodule ℂ L), (∀ y ∈ S, ⁅X, y⁆ ∈ S) → ∀ y ∈ S, T y ∈ S) ∧
    (∀ c y, y ∈ Fge b w c → T y - y ∈ Fgt b w c) ∧
    IsUpper b w T ∧ gr b w T = 1 ∧
    ∀ p : ι → Prop, LinearMap.det (1 + (T - 1) * proj b p) = 1

end Langlands.RealReductive
