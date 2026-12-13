# The regular fundamental lemma for the unitary chart

`unitaryRegularFundamentalLemmaOfCore` proves `UnitaryRegularFundamentalLemmaOfCore`. The relative spherical hypothesis is applied separately at each completion of the totally real field above the rational prime. The unit conclusion is already available as `unitaryRegularUnitFundamentalLemma`, so the relative unit hypothesis is unnecessary in this proof.

## Spherical comparison

Take spherical extensions of the rational chart functions on the products of relative groups. The subgroups in both products are the simultaneous multiplier-one kernels. `tensorIdentity_of_weightedSum` reduces the comparison of the tensor expansions to an equality of weighted Hecke sums.

For each coset, choose a diagonal power followed by an upper unipotent matrix as in its Iwasawa exponent specification. `weight_out` replaces the chosen coset representative by this product using right invariance and the level comparison. Regrouping matrices by the places of the totally real field preserves the diagonal powers and upper unipotence. The ordinary weight is therefore the product of the local `powerWeight` values. On the extended side, the two matrix copies give the same product at the difference of each exponent and the reversed exponent at the conjugate place. This is precisely `normExponents` on the original labels.

`UnitarySphericalBaseChange.sum_weight` applies the prescribed Satake identity to this common weight after division by the unitary normalization. This proves `cm_tensorIdentity`. The result applies to every spherical base change satisfying the prescribed identity, including arbitrary finite linear combinations of Hecke cosets.

## Orbital comparison

`unitaryRegularStableMatching_of_tensorIdentity` uses the relative spherical hypothesis for the local data, then the product and multiplier-kernel comparisons and the transport of compatible centralizer measures. It yields integrability, stable matching and the required vanishing outside the norm image. The rank hypothesis for the local data follows from the rank bound on the central simple algebra.

The product and associated-element comparison is based on Clozel (1990), §6.1, pp. 282–285. For the unit comparison see Kottwitz, *Compositio Mathematica* **60** (1986), §4, pp. 249–250. The finite weighted sum and the separate quadratic coordinates at each place are the implementation of the comparison in these chart conventions.
