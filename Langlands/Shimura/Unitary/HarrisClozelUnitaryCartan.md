# Cartan decomposition for the local unitary chart

`unitaryCartanDatum` restricts the similitude chart Cartan decomposition to the unitary subgroup at an unramified place. Its lattice consists of cocharacters of multiplier exponent zero, with the inherited dominant set and dominance order.

For a point of the similitude level, `exists_torus_level_multiplier` constructs a diagonal level point with the same multiplier. Start with `multiplierTorusPoint` from `UnitaryRestrictedSphericalMatchingReduction`. Its multiplier has valuation one. The argument of `UnitaryChartIwasawa` then strips off the cocharacter part without changing the multiplier.

For a unitary point, write its image as $k t l$ using `exists_cartan` for the similitude group. The multiplier of the cocharacter point $t$ is that of $k^{-1}l^{-1}$ and therefore has valuation one. Its multiplier exponent vanishes, so $t$ itself has multiplier one. Take a diagonal level point $u$ with the multiplier of $k$. It commutes with $t$, and the new level factors $k u^{-1}$ and $u l$ lie in the unitary image. This proves `exists_unitary_cartan`.

The cocharacter valuation and dominance bound follow by inclusion in the similitude chart. Compactness and openness of the unitary level imply finiteness of the cosets in each double coset. Applying `CartanDatum.satake_injective` gives injectivity of the unitary Satake transform over the complex numbers and hence commutativity of the complex level Hecke algebra.
