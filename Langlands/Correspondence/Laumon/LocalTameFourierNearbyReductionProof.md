# Proof of the reduction of the tame character formulas to nearby stalks

`localFourierTameNearbyReduction` proves
`LocalFourierTameNearbyReductionStatement`. The six formulas on the
canonical nearby stalks imply Laumon (1987), Proposition (2.5.3.1), printed
p. 165, for every compatible system of local vanishing-cycle maps.

`isEquivariantlyIsomorphic_of_equivariantIso` is the general step. Suppose
`e : M ≅ M'` intertwines families `ρ₁` and `ρ₂`, and `ρ₁` is equivariantly
isomorphic to `ρ`. Then `ρ₂` is equivariantly isomorphic to `ρ`, by the
inverse of `e` followed by the given isomorphism.
`localFourierStalk_equivariantlyIsomorphic_of_nearby` applies this to
`localFourierNearbyComparisonIso` and its equivariance theorem
`localFourierNearbyComparisonIso_equivariant`.

The proof of the reduction applies this transport to the two equivariant
formulas for the trivial line and the two for the Kummer line. For the
`(∞,∞')` terms, vanishing passes from the nearby stalk to
`localFourierInfinityInfinity` along the inverse comparison isomorphism.
