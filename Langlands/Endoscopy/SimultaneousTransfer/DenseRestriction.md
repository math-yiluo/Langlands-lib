# Matching on a dense open subset of the auxiliary Levi

In the constant term comparison of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.11(i), pp. 95–96, one must compare restrictions from several elliptic occurrences. Their sets of common rows can differ. The argument here shows how to compare them even if the matching sums on the smaller group are only known on the common rows of each occurrence.

For characteristic-zero nonarchimedean data, `LocalMatching.GenericSolution` means that the equations for one source class hold on some dense open subset of the regular auxiliary space, contained in the allowed row set. Two such solutions for the same source class agree under stable local constancy. Indeed, the intersection of the two open dense sets is dense, and the stable evaluations there separate stable classes by `Stable.eq_of_dense`. Every solution of the full equations is a generic solution by `interior_rows_dense`. Conversely, `GenericSolution.solves` uses stable local constancy and `SliceVariation` to extend the equations to the whole row set.

## Dense interiors

`interior_ambient_dense` first applies `LeviCoordinates.dense_pull` upstairs to the interior of the ambient regular set. Regularity is preserved by rational conjugation by transporting its centralizer model along an inner isomorphism. Downstairs, the same pullback argument applies to the interior of the ambient strong norm locus by `normDensity` and `NormData.strong_conj`. The auxiliary projection is open, so the downstairs condition pulls back to a dense open one upstairs. Restricting both conditions to the regular auxiliary space preserves their open density by `NormData.dense_on_regular`. On the intersection the commuting projection square gives the required ambient row. Intersecting with the interior of the lower row set gives `interior_common_dense`.

## Restriction

`generic_relevant` assumes the row laws, compatible Levi data, a pair action for the change of identification, and one solution of the ambient equations. It intersects the interior of the common rows with the interior of the locus admitting an auxiliary partner. On this dense open set the coefficient transformation `PairAction.coeff` and the substitution `Compatible.sourceRow` combine with target restriction and the symmetry action through `Solves.eval_restrict`. The resulting class solves the lower equations generically at the source constant term. This comparison requires neither a lower transfer map nor lower `SliceVariation`.
