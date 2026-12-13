import Langlands.Representation.RealReductive.CartanTraceForm
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Langlands.Representation.RealReductive.CompactCartanIntegralCover

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- The pullback of every compact Cartan half sum is analytically integral on a
cover admitting an even, reversion-normalized lift of the adjoint action. -/
def AdjointSpinRhoStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)
    {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (S : RealReductiveGroup B H) : Prop :=
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (𝔰 : LieSubalgebra ℝ S.lieAlgebra)
    (p : H →* G) (e : 𝔰 ≃ₗ[ℝ] 𝔱) (j : H →* CliffordAlgebra Q),
    R.IsCompactCartan 𝔱 → S.IsCompactCartan 𝔰 → IsCompactCartanCover R S 𝔱 𝔰 p e →
    (∀ h : H, CliffordAlgebra.involute (j h) = j h ∧
      CliffordAlgebra.reverse (j h) * j h = 1 ∧
      ∀ X : R.lieAlgebra,
        j h * CliffordAlgebra.ι Q X = CliffordAlgebra.ι Q (R.adjoint (p h) X) * j h) →
    ∀ Δ, R.IsPositiveSystem 𝔱 Δ →
      S.IsAnalyticallyIntegral 𝔰 ((RealReductiveGroup.rho Δ).comp e.toLinearMap)

end Langlands.RealReductive
