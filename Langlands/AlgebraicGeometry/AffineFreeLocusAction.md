# The free action on the principal open

This module compares the quotient of `FiniteFreeSchemeAction` with the given
invariant-ring map via `AffineFreeLocus.desc_affine`. It also gives a way to
use the quotient with an indexing group in another universe.

Suppose the image of `d` lies in the difference ideal of each nonidentity
`g`. `free_ring` proves that for any ring map `y` out of `B` with `y(d) ≠ 0`,
the composites with `ρ g` are pairwise distinct. Equality for `g` and `h`
would force every difference for `g * h⁻¹` to vanish under `y`. To prove
`free_scheme` for a map from a nonempty scheme `T` to the inverse image of
`D(d)`, precompose with a residue field point of `T`. The resulting ring map
satisfies the required nonvanishing by `field_mem_base`.

`freeAction` takes a group `H` in the universe of the schemes and a group
isomorphism `e : H ≃* G`. It packages `act ρ d (e h)⁻¹` as the automorphism
at `h`, since `FiniteFreeSchemeAction` uses diagrammatic composition order.
The assertions about the original left action retain their original indices.

For finite `H`, `effective` constructs inverse maps between the affine quotient
and `D(d)`. The first descends the restriction by the coequalizer property of
`FiniteFreeSchemeAction.quotient`. The second descends its quotient map using
`desc_affine`, under the hypotheses that `B` is a domain, `A → B` is injective,
`d ≠ 0` and every invariant comes from `A`. Uniqueness in these two universal
properties proves the inverse laws. Transport along this isomorphism proves
finiteness, étaleness, surjectivity and the kernel-pair property for `cover`.

`graph_colimit` identifies each inclusion of the `H`-indexed relation
coproduct in this kernel pair by checking its two projections. Reindexing by
`h ↦ (e h)⁻¹` gives the universal property of the cofan of the original graphs.
`connected_orbit` lifts a pair of points with common image to the relation and
applies `connectedHom_factor_coproduct` to obtain a single group element
whenever the test scheme is connected.
