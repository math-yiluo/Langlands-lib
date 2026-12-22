# Products in the enlarged Levi sum

Arthur, *A stable trace formula I. General expansions*, §10, pp. 138–141,
uses products $\delta\times\ell$ in the Levi terms. In the identity part
one can index the terms by finite supports before restricting to products.
This operation keeps different proper pairs with the same extended image
separate, as is required for counting in (10.13).

`ProductSummand q` selects occurrences in `EllipticSummand q`
whose **extended** index factors as $\delta\times\ell$. Both the proper
and residual alternatives are allowed. `factors` chooses the pair,
which is unique by injectivity. `ProductLaws` requires multiplicativity
of transfer factors for these indices and vanishing of every ordinary
product coordinate in the remaining rows of this support. The second
condition concerns entries of the transfer row. Vanishing of one
particular unweighted integral would not justify it for weighted rows.

`contract_eq_products` expands the elliptic vector by `map_ellipticVector`.
It drops the nonproducts by the second law and applies `contract_product`
to each remaining term. `IdentityParts.Term` takes the disjoint union
for the full group and all proper Levis. `block_eq_products` applies
this computation to `block_eq_contract`. The result is

$$
\sum_x w_x b_x r_x v_x,
$$

where `weight` is the relative Weyl ratio times the endoscopic weight,
`coeff` is the corresponding lower or residual elliptic coefficient,
`integral` is the transferred integral at the extra places, and `image`
is the old projected or induced distribution. For the full group the
relative Weyl ratio equals one and the transferred integral is the stable
unit evaluation. This identity assumes `IdentityParts`, elliptic support,
and the product laws. It does not require a comparison theorem.

`Distinguished` selects residual occurrences. By `stableSource_of_comparison`,
if the unipotent comparison holds at the enlarged level for the full
group and its proper Levis, and `CoefficientRecursionStatement` holds,
these residuals come from stable elliptic indices on quasi-split groups.
The other occurrences have admissible stable auxiliary sources. The
weighted fundamental lemma and the global counting of these occurrences
are separate from this expansion.
