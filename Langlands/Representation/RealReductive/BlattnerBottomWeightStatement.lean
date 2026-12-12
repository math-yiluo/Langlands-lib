import Langlands.Representation.RealReductive.BlattnerModel

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Multiplicity one and support above the bottom weight from the Blattner spectrum. -/
def BlattnerBottomWeightStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ (lam : 𝔱 →ₗ[ℝ] ℂ), R.IsHarishChandraParameter 𝔱 lam → R.IsRegularParameter 𝔱 lam →
  ∀ (V : Type w) [AddCommGroup V] [Module ℂ V]
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V), R.HasBlattnerSpectrum 𝔱 lam d →
    let P := R.positiveRootsOfForm 𝔱 lam
    let C := R.compactPositiveRoots P
    let b := lam + RealReductiveGroup.rho P - (2 : ℝ) • RealReductiveGroup.rho C
    Module.finrank ℂ (R.compactCartanHighestWeightSpace C d b) = 1 ∧
    ∀ ν : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanHighestWeightSpace C d ν ≠ ⊥ →
      ∃ L : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ L, α ∈ P) ∧ ν = b + L.sum

end Langlands.RealReductive
