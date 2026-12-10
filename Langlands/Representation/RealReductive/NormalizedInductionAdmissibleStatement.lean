import Langlands.Representation.RealReductive.InductionRepresentation

/-! # Admissibility of normalized induction from a finite-dimensional representation -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **Normalized induction from a finite-dimensional representation of the zero Levi is
admissible** (Knapp 1986, the compact picture of §VII.1, printed p. 169, and Proposition 8.4
with its proof, printed pp. 207–208; Wallach 1988, 5.2.1–5.2.2, printed pp. 140–141). For every
linear real reductive group `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact`, every parabolic pair `P`, every
Hilbert representation `σ` of the zero Levi subgroup on a finite-dimensional space and every
complex exponent `ν`, the normalized induced representation `P.normalizedInductionRep σ ν` is
admissible for `K`: every continuous finite-dimensional representation of `K` has a
finite-dimensional space of intertwiners into it (`IsAdmissibleLC`). -/
def NormalizedInductionAdmissibleStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup), FiniteDimensional ℂ σ.Space →
    ∀ ν : P.ComplexDual, IsAdmissibleLC (P.normalizedInductionRep σ ν) R.maximalCompact

end Langlands.RealReductive
