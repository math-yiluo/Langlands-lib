import Langlands.Representation.RealReductive.CompactCartanKRootBasis

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

open RealReductiveGroup

/-- Transformation of the noncompact denominator under a compact Weyl substitution. -/
def CompactCartanNoncompactDenominatorStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ P : Set (𝔱 →ₗ[ℝ] ℂ), R.IsPositiveSystem 𝔱 P →
  ∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱))
    (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱) (X : 𝔱),
    let Y : 𝔱 := ⟨R.adjoint (n : G)⁻¹ X, hn _ X.property⟩
    let C := R.compactPositiveRoots P
    let N := P \ C
    let ρ := rho P - rho C
    (∏ᶠ α ∈ N, (1 - Complex.exp (α Y))) =
      (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
        Complex.exp (ρ X + ρ Y) * ∏ᶠ α ∈ N, (1 - Complex.exp (-α X))

end Langlands.RealReductive
