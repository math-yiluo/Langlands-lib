# Products of normalizations over the base curve

This is an internal construction for comparing two families that differ by
the action of a relative finite étale group. For a curve $X\to A$ and a
cover $Y\to X$, let $M$ be a simultaneous normalization over $S\to A$ with
source $Z$. Assume $Y\to A$ is locally of finite type and quasi-compact.
Given a finite étale scheme $U\to X$ and an automorphism $\sigma$ of
$U\times_X Y$ over $X$, `RelativeLift.product` is a simultaneous
normalization for $U\times_X Y$ over the same parameter. Its source is
$U\times_X Z$ and its map to $U\times_X Y$ is the product map followed
by $\sigma$. The parameter is obtained by projection to $Z$.

The proof cancels the defining pullback of $U\times_X Y$ from the one of
$U\times_X Z$ to get `whisker_square`. Pasting with the square of the
inverse of $\sigma$ gives the pullback along the finite étale map
$\operatorname{pr}_2\circ\sigma^{-1}$. This allows the use of
`NormalizationFamily.etaleLift`. For `product_cart`, paste a second
instance of `whisker_square` with the cartesian square of the given arrow.
The two products have the same twist, so the required compatibility with
the map to the cover follows by functoriality. If $U\to X$ is also
surjective, `cover_property` carries the generically étale cover hypotheses
to the product by base change and composition.

The auxiliary lemmas concern arbitrary normalization families. `cart_comp`
pastes cartesian squares. `cart_unique` gives uniqueness of a cartesian
arrow over a fixed parameter map in the presence of a universal family.
Compose both arrows into the universal family, use uniqueness there and
cancel using the pullback square of the intermediate family. Finally,
`cart_compare` compares two cartesian arrows with a common target over the
same parameter map by the universal property of a pullback and cancellation
of the right square.
