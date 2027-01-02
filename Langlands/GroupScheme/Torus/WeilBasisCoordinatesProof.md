# Pointwise compatibility of the Weil presentation

`weilBasisCoordinates` proves `WeilBasisCoordinatesStatement`. It follows the
Galois descent construction of `inducedTorusWeilDecomposition`, starting with the
given basis $b$ of the characters of $T_L$ and retaining the action of the
resulting isomorphism on characters.

The permutations of the basis define a Galois action on its index set $I$.
`FiniteGaloisOrbits.exists_finite_fields` realizes this set as the disjoint union
$J$ of the embedding sets of intermediate fields $E_i$, with the Galois group
acting by postcomposition. The equivariance of the resulting bijection
$e:J\to I$ gives the asserted transformation rule for the individual characters.

Put $W=\operatorname{Res}_{(\prod_i E_i)/k}\mathbb G_m$. The tensor product
decomposition over $L$ splits $W_L$ and identifies its character group with
$\mathbb Z^J$. In these coordinates the action on characters is inverse pullback.
Thus the map from characters of $W_L$ to those of $T_L$ given by
$$
 m\longmapsto \sum_{j\in J}m_j b_{e(j)}
$$
is a Galois-equivariant isomorphism. By
`IsSplitTorus.exists_iso_of_equivariant_characterEquiv` it is pullback along
the base change of an isomorphism $a:T\to W$ defined over $k$.

For an individual $j$, `coordinate_character` uses the exponent vector supported
at $j$ with value one. Its pullback is $b_{e(j)}$. Evaluating the corresponding
monomial on $a_L(x)$ by `WeilGm.productEmbeddingCharacterEquiv_symm_points`
leaves precisely the $j$th coordinate. This works over every test scheme over
$L$ and also gives the required universal assertion when $J$ is empty.
