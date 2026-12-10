import Langlands.Representation.RealReductive.GlobalCharacterStatement
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.ParabolicSubgroups

/-! # Admissibility and `K`-type bounds pass to normalized induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Normalized induction carries admissibility and `K`-type multiplicity
bounds from `M` to `G`, at every complex exponent. If `σ` is admissible for
`K ∩ M`, then `P.normalizedInduction σ ν` is admissible for `K`. If the
`K ∩ M`-types of `σ` have multiplicity at most `C dim`, then the `K`-types of
`P.normalizedInduction σ ν` have multiplicity at most `C dim`. See Knapp 1986,
proof of Proposition 8.4 and Remark (1) after it, printed pp. 207–208. -/
def InductionKTypeTransferStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    (Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact →
        Langlands.Archimedean.IsAdmissible (P.normalizedInduction σ ν).action
          R.maximalCompact) ∧
      ∀ C : ℝ, HasKTypeMultiplicityBound P.zeroLevi σ C →
        HasKTypeMultiplicityBound R (P.normalizedInduction σ ν) C

end Langlands.RealReductive
