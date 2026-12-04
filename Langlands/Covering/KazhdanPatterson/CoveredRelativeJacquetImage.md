# The image of the block tensor on relative Jacquet coinvariants

Setting: \(F\) is a nonarchimedean local field, \(n\) is nonzero in \(F\), and all covers have coefficients in the \(n\)-th roots of unity. The ambient cocycle \(\sigma\) of rank \(r\) has local splitting data and comparison map data from the block Levi cocycle of a block shape \(B\) of positive length (block cocycles \(\kappa_i\), pairing \(H\), integer \(c\)); each twisted block cover has its own local splitting data, and \(S\) refines \(B\). The inputs are genuine smooth representations \(\pi_i\) of the block covers, a genuine smooth representation \(\tau\) of the covered Levi of \(B\), and a map from the determinant-power tensor of the \(\pi_i\) to the determinant-power restriction of \(\tau\). Irreducibility of the \(\pi_i\) and of \(\tau\), and nonvanishing of the map, are assumed where stated. The normalized statements take a character \(\chi\) of the covered fine Levi and characters \(\chi_i\) of the inner covered Levis; the intertwining and central-scalar statements assume that \(\chi\) and \(\prod_i \chi_i\) agree on power tuples, and the translation statements assume more, as described below.

The determinant-power tensor intertwiner pulls back through the covered
product projection. The pullback of its domain is the restriction of the
external tensor of the whole block actions. Its radical coinvariants
map to the actual relative radical coinvariants of the coarse tensor
because the power projection maps the product radical onto the relative
radical.

The whole block tensor is irreducible when its factors are irreducible.
The determinant-power restrictions are semisimple by finite-index
Clifford theory, and diagonal lifts from the inner Levis give normalizing
representatives for the power cosets. If the external tensor has nonzero
radical coinvariants, these properties make the induced map of
coinvariants nonzero.

The fine Levi contains representatives for all power cosets of the coarse
Levi. Translates of the original intertwiner's image by the fine Levi
therefore span the irreducible coarse tensor. Their images under the
Jacquet quotient span its normalized action.

On the power subgroup of the product fine Levi, the normalization
characters agree by the product formula for the relative modulus.
The map on representatives is thus equivariant for the normalized
actions, and the product coinvariant equivalence reads its source as the
external tensor of the individual normalized Jacquet representations.

A tuple \(w\) from the whole product of the inner covered Levis yields a
translated intertwiner `blockTensorPowerTranslate` by conjugating the
source by \(w\) and the target by its lift \(l\) to the covered fine Levi.
`blockTensorRelativeCoinvariantMap_translate` assumes the stronger
compatibility \(\chi(l) = \prod_i \chi_i(w_i)\) at that tuple, which is not
implied by agreement on power tuples alone. Under it the two
normalization factors cancel, so the translated map on coinvariants is
the normalized target action of \(l\) after the original map and the
normalized source action of \(w^{-1}\).

`exists_blockTensorPowerTranslate_ne_zero` assumes this compatibility for
every tuple \(w\). For the actual inverse half-moduli it is supplied by
`refinedCoveredInverseHalfCharacter_blockCoverLift`. If the external
normalized Jacquet source is irreducible, the orbit of any nonzero source
vector spans, so a nonzero composite of the original map with an
intertwiner out of the relative Jacquet module is detected on that vector
by one of the translated maps.
