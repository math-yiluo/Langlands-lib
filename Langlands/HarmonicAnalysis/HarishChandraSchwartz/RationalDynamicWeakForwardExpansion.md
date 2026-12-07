# Weak coefficient expansion from a forward continuation

`dynamicWeakCoefficientTensor_eq_sum_of_forwardContinuations` uses the full-domain
forward compact continuation on the contragredient of each inducing object, with
a nonempty open subset of its domain. It gives the same branch evaluations as
`dynamicWeakCoefficientTensor_eq_sum_of_continuedBranches` from these forward data.

The proof uses irreducibility to choose a nonzero smooth dual vector in each
branch, then constructs the two Jacquet maps with `exists_dynamicWeakJacquetBranch`.
The length bound and pairwise inequivalence give the weak coefficient sum through
`dynamicWeakCoefficientTensor_eq_sum_of_JacquetMaps`. The compact-cell evaluation
identity replaces the Jacquet maps by compact restriction and forward dual
intertwining. This is the branch argument of Waldspurger, *La formule de
Plancherel pour les groupes p-adiques*, Proposition V.1.1, pp. 289–292.
