import Langlands.Representation.RealReductive.SphericalFunction

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- The length of a conjugator is controlled by the length of the conjugate,
uniformly for compact families of parameters having compact centralizer. -/
def CompactCentralizerLengthStatement : Prop :=
  ∀ C : Set G, IsCompact C →
    (∀ y ∈ C, IsCompact (Subgroup.centralizer ({y} : Set G) : Set G)) →
    ∃ B : ℝ, 0 < B ∧ ∀ y ∈ C, ∀ x : G,
      R.cartanLength x ≤ B * (1 + R.cartanLength (x⁻¹ * y * x))

end Langlands.RealReductive
