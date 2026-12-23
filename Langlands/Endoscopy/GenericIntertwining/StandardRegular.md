# Continued product for a maximal move

This module derives a nonarchimedean standard-operator identity for the maximal factorization of AGIKMS v3, §§2.1–2.3, in particular p. 41. The parameter is an unramified character at the middle Levi. The two outer parabolics are transported to this Levi using the first representative and the inverse of the second.

## Region of the identity

`CompactModel.ContinuedStep` stores three rational compact-picture presentations from a single nonempty open set `initial`. Its `nonempty` theorem constructs them for admissible inducing data of finite length from the position, block pairing and maximal move hypotheses. It takes the common open subset of the three full convergence domains and applies `PairOn.nonempty` to each pair. The intersection `regular` of the three denominator nonvanishing sets contains `initial` and is open and dense. Density follows from nonvanishing of each denominator on the nonempty initial set and the density theorem for regular functions on the unramified parameter space.

## Three maps in the original models

Fix a scalar Haar measure, a regular parameter, and an equivalence from the translate of the source inducing representation to the twist of the middle Levi data. The maps `first`, `second` and `total` use the continued ambient operators, translated back to the Weyl models and rescaled by the integer-ring masses. The agreement lemmas identify them on `initial` with `weylPair` and the two instances of `returnPair` used for the standard integrals.

`total_eq_comp` proves that `total` equals `second` after `first`, followed by the inducing-space map `p.align` accounting for the chosen composite lift. Block pairings and the maximal move imply distance additivity in the middle frame, so `PairOn.operator_comp` applies at the specified regular parameter. `Positions.dimension` gives the simultaneous addition of inversion dimensions required by `CompactModel.returnStandard_comp`. The argument leaves the Whittaker functionals and scalar normalizing factors separate. It does not assert regularity of these unnormalized families at every tempered parameter.
