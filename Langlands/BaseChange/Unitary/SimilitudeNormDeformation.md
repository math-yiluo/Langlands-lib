# Deformation of a similitude norm pair

Clozel, *The fundamental lemma for stable base change*, Duke Math. J. **61**
(1990), p. 292, varies a twisted element by a point of its twisted centralizer
to move its stable norm in the ordinary centralizer. The ordered product in
`SimilitudeGlobalTests` gives the precise power in this operation.

If `b` is in the twisted centralizer of `u`, then `u * θ b = b * u`.
Applying successive powers of `θ` and multiplying gives
`N_r(u) * θ^r b = b * N_r(u)` for every `r`. The recurrence for `N_r` then gives
`N_d(b * u) = b^d * N_d(u)`. The two geometric conjugation equalities for
`g` and `a` multiply to identify the norm of `b * u` with the diagonal image
of `a^d * g`. The result applies on the actual affine point functors.

The module also relates the iterate definition of the norm to `orderedNorm`,
proves the telescoping formula for twisted conjugation, and checks homomorphism
compatibility of the ordered products. For a periodic action, the telescoping
formula shows that a cyclic shift of the norm is conjugation by `u`, and that
every twisted-centralizer element commutes with the norm.
