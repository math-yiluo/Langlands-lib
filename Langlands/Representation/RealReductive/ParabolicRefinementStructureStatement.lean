import Langlands.Representation.RealReductive.ParabolicRefinement
import Langlands.Representation.RealReductive.ParabolicSubgroups
import Langlands.Representation.RealReductive.LeviGroup

/-! # The Langlands decomposition of a refined parabolic pair -/

set_option autoImplicit false

namespace Langlands.RealReductive

open scoped Pointwise

universe u v

/-- Let `P = M_P A_P N_P` be a parabolic pair of `G` and `Q = M_Q A_Q N_Q` a parabolic pair
of its zero Levi `M_P`. The refinement `P' = P.refinement Q`, with split component
`𝔞' = 𝔞_Q ⊕ 𝔞_P` (`P.refinementSplitEquiv Q`), has Langlands decomposition
`M_Q (A_Q A_P) (N_Q N_P)`: its split subgroup is `A_Q A_P`, its nilradical subgroup is
`N_Q N_P` and its zero Levi subgroup is `M_Q`, all seen in `G` through the inclusion of
`M_P`. Its half-sum of positive roots restricts to `ρ_Q` on `𝔞_Q` and to `ρ_P` on `𝔞_P`.
See Knapp 1986, §VII.2, item (4) (double induction formula), printed pp. 170–171. -/
def ParabolicRefinementStructureStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (Q : ParabolicPair P.zeroLevi),
    ((P.refinement Q).splitSubgroup : Set G) =
        (Q.splitSubgroup.map P.zeroLeviSubgroup.subtype : Set G) *
          (P.splitSubgroup : Set G) ∧
      ((P.refinement Q).nilradicalSubgroup : Set G) =
        (Q.nilradicalSubgroup.map P.zeroLeviSubgroup.subtype : Set G) *
          (P.nilradicalSubgroup : Set G) ∧
      (P.refinement Q).zeroLeviSubgroup =
        Q.zeroLeviSubgroup.map P.zeroLeviSubgroup.subtype ∧
      (∀ X : Q.splitPart, (P.refinement Q).rho (P.refinementSplitEquiv Q (X, 0)) = Q.rho X) ∧
      ∀ Y : P.splitPart, (P.refinement Q).rho (P.refinementSplitEquiv Q (0, Y)) = P.rho Y

end Langlands.RealReductive
