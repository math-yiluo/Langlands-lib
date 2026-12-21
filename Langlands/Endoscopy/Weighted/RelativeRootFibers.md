# Orthogonal fibres of relative roots without a double

For the relative root arrangement in the Levi sums of C. Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*, arXiv:2611.26750v1,
§§16–17, the restriction of absolute roots can yield a nonreduced system.
This module derives a coroot construction in the coordinates of
`FixedLeviRow`. The hypotheses `LeviDirections` give an invariant direction
regular on all roots, so no restricted root vanishes identically.

`exists_no_double` maximizes the norm among the integral nonnegative
multiples of a given relative root that are still roots. The maximum is
positive and doubling it increases the norm. For the resulting root $r$,
`fiber_orthogonal` treats any distinct absolute roots above $r$. Their sum
would restrict to $2r$, and their difference to zero, so neither is a root.
They cannot be negatives of one another either. The root string criterion
`RootPairing.pairing_eq_zero_of_add_notMem_of_sub_notMem` then gives
orthogonality.

The action on the datum permutes the full fibre of any restricted root.
Consequently its sum of absolute coroots defines a fixed vector
`fiberCoroot`. Evaluation of another root gives the integral sum of the
absolute pairings. For a root without a double, orthogonality leaves only
the diagonal contribution of two in `inner_fiberCoroot_self`.
