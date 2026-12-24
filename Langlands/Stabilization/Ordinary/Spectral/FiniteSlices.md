# Finite label sums in discrete stabilization

Consider the grouping by infinitesimal character in Arthur, *A stable trace formula III*, §9, p. 129, applied to the discrete expansion of *A stable trace formula I*, §3, (3.6). This module gives a sufficient condition for computing the recursive distributions at a fixed nonnegative radius by finite sums. The bound depends on the projected adelic test.

For a diagram with parameters `P`, `visibleLabels i t x` contains two kinds of labels.

* Each ordinary class of nonzero coefficient whose character is nonzero at `x` contributes its label.
* For every active proper class `c`, take the chosen representative of the transfer of `x` and the radius shifted along the link. Push forward all labels where the residual slice on that representative is nonzero.

This choice allows cancellation between distinct characters or between distinct transfers. For any further grouping `p`, a label outside the image of `visibleLabels` has zero ordinary slice, since every individual character in the fibre vanishes. `auxiliarySlice_zero` uses `auxiliarySlice_hasSum` to deduce the analogous vanishing within each active proper class. The finite expansion of `combine` then gives zero for the proper slice. The two defining identities for subtraction and endoscopic assembly give the residual and endoscopic cases.

`finite_visibleLabels` assumes `DiscreteComponent.FiniteProfiles` on each component at every nonnegative radius in the diagram. `Site.locallyFinite_of_profiles` gives finiteness of the ordinary contribution. For the proper terms, induction on the diagram rank applies at the shifted radii, which remain nonnegative. Use `residualSlice_support` with the identity grouping at the child and take a finite union of images over the active classes.

`sum_slices` computes all four distributions on any finite set containing the grouped labels by truncating their `HasSum` identities. In particular one can take the image itself under the profile hypothesis. No injectivity of the parameter maps is needed. This does not imply finiteness uniformly over tests or radii, or finiteness of the individual additional endoscopic characters in a coefficient expansion.
