# Symmetric roots at a common barred point of a covering Levi

The declarations in `CoveringLevi` use [the root comparison for a covering Levi](../DiagramLeviRoots.md).

For the Lie factors in Waldspurger §2.7 and §5.4,
`PinnedLieTarget.CommonMatch` presents the matching data of a group
expansion in the root chart of the pinned Lie target. Both use the same
characters and signed denominators before the orbit scale adjustment.
The semisimple shifts and exponential arguments can differ. The
comparison of the two barred points on the covering Levi is
required only on its roots. `ofSigned` gives this presentation for the
signed norm data when the covered points agree.

For an index contributing to the Lie product, the corresponding root
of the connected centralizer is either the indivisible restriction or
twice that restriction. `common_sign` applies the folding identities
to both shifts. Their norm values are both one in the first case and
both minus one in the second. This fixes the scale used in the Lie
root value.

`common_root` lifts each symmetric centralizer root to the cover and uses the
injective map from the splitting field to the separable closure.
`common_differential` then writes each of these equal root values as
the corresponding norm differential divided by the scale. Cancelling
the common nonzero scale gives equality of the differentials on the
contributing indices.

`CommonMatch.product` applies the common denominator calculation to
identify `MatchedRoots.explicitLie` with the target Lie product.
`base_eq` combines this calculation with character pullback and a
change of pinning. Those two compatibilities remain explicit inputs.
