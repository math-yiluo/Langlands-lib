# Proof of the Langlands decomposition of a refined parabolic pair

The theorem `Langlands.RealReductive.parabolicRefinementStructureStatement` proves
`ParabolicRefinementStructureStatement`. Let `P = M_P A_P N_P` be a parabolic pair of `G`,
`Q = M_Q A_Q N_Q` a parabolic pair of the zero Levi `M_P`, and `P' = P.refinement Q`, whose
split component is identified with `𝔞_Q ⊕ 𝔞_P` by `P.refinementSplitEquiv Q`. The five
clauses of the statement are as follows.

- **Split subgroup** `A_{P'} = A_Q A_P`: this is `ParabolicPair.refinement_splitSubgroup`
  of `ParabolicRefinementLevi`.
- **Nilradical subgroup** `N_{P'} = N_Q N_P`: this is
  `ParabolicPair.refinement_nilradicalSubgroup` of `ParabolicRefinementNilradical`.
- **Zero Levi subgroup** `M_{P'} = M_Q`: `ParabolicPair.refinement_zeroLeviSubgroup_eq_map`
  proves it from the group isomorphism `ParabolicPair.refinementZeroLeviEquiv` of
  `ParabolicRefinementLevi`, which sends `m ∈ M_Q` to `m` itself
  (`ParabolicPair.coe_refinementZeroLeviEquiv`). An element `g ∈ M_{P'}` is the image of its
  preimage under this isomorphism, which lies in `M_Q`. Conversely, an element of `M_Q` is the
  image of itself, so it lies in `M_{P'}`.
- **Half-sums** `ρ_{P'} = ρ_Q` on `𝔞_Q` and `ρ_{P'} = ρ_P` on `𝔞_P`:
  `ParabolicPair.rho_refinement_left` and `ParabolicPair.rho_refinement_right` specialize
  `ParabolicPair.rho_refinement` of `ParabolicRefinementRho`,
  `ρ_{P'}(X + Y) = ρ_Q(X) + ρ_P(Y)`, to `Y = 0` and to `X = 0`, using that `ρ_P` and `ρ_Q` are
  linear.

This is the decomposition `M_Q (A_Q A_P) (N_Q N_P)` of the refined parabolic used for induction
in stages in Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter VII, §2,
item (4), printed pp. 170–171.
