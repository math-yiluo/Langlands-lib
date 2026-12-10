import Langlands.Representation.RealReductive.GlobalCharacterStatement

/-! # Admissibility and the linear `K`-type bound for irreducible unitary representations -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- An irreducible unitary Hilbert representation of a linear real reductive
group is admissible for the maximal compact subgroup, and its `K`-type
multiplicities are at most a constant multiple of the dimensions of the types.
See Wallach 1988, Theorem 3.4.10, printed p. 85, and Knapp 1986,
Theorem 8.1, printed p. 205. -/
def IrreducibleUnitaryMultiplicityStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v, w} G),
    π.IsUnitary → π.IsIrreducible →
    Langlands.Archimedean.IsAdmissible π.action R.maximalCompact ∧
      ∃ C : ℝ, HasKTypeMultiplicityBound R π C

end Langlands.RealReductive
