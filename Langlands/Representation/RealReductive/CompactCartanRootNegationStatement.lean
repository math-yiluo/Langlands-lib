import Langlands.Representation.RealReductive.HarishChandraParameter

/-! # Opposite roots of a compact Cartan subalgebra -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every root of a compact Cartan subalgebra is purely imaginary on the real Cartan,
and its negative is again a root. -/
def CompactCartanRootNegationStatement (R : RealReductiveGroup A G) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
    ∀ α : 𝔱 →ₗ[ℝ] ℂ, R.IsRoot 𝔱 α → (∀ X : 𝔱, (α X).re = 0) ∧ R.IsRoot 𝔱 (-α)

end Langlands.RealReductive
