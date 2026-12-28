# From the full comparison to vanishing on product spaces

Arthur, *A stable trace formula III*, §4, Proposition 4.2 (p. 45) compares the discrete terms on restricted tests. The full identities and multiplier estimate on pp. 48–49, the limiting argument (4.5)–(4.6) on pp. 50 and 53 and the proper Levi analysis in Lemma 4.3 on pp. 54–61 motivate the analytic hypotheses below. The product-space conclusion follows the removal of restrictions in §5, Lemma 5.1 and Corollary 5.2 (pp. 63–73). This module gives a conditional variant using finite interpolation at each radius.

## Input at one test

Write $L_t$ for the discrete comparison at a finite level. `FiniteTransportAt` requires the residual coefficients of the original test $f$ to have finite support separately at each nonnegative radius. It requires one action $g\mapsto u(g)$ for the bounded multipliers, compatible with transport through the diagram, and one family $D_t(g)$ of finite proper Levi expansions in a common strip. The expansion may vary with $t$. The sign convention for $D$ is fixed by requiring

$$
  \sum_{t\ge 0} \bigl(L_t(u(g))-D_t(g)\bigr)=0
$$

as a `HasSum` for every bounded test $g$ of positive support bound. The same signed summands must satisfy `Multiplier.Estimate`. The choices may depend on $f$. No common strip is assumed for the discrete support.

`FiniteTransportAt.atRadius` uses `LeviExpansion.eventually_estimate` to obtain a finite approximation at any chosen nonnegative radius, including zero. The estimate has positive rate. Under `NullThrough` at the rank of the site, `Transports.actsOn` supplies the recursive multiplier action. This part uses only the second conjunct of `FiniteTransportAt`.

## Removal of restrictions

`difference_on_products_of_finite` uses the endoscopic minus ordinary comparison with no rows. `stable_on_products_of_finite` uses the quasisplit residual with the stable rows of a model whose stably null subspace equals the regular stable kernel. In each proof the finite residual support combines with the approximation and action to force vanishing on `Q.restricted`, by `FiniteSeparation`. `ProductConditions.eliminate` then uses the assumed local expansions and `Spectra` for the chosen label. The difference vanishes on the allowed product span and the quasisplit residual vanishes on its intersection with the unstable subspace. These results require the analytic and local hypotheses on the given spaces. They do not assert that the products exhaust every level.
