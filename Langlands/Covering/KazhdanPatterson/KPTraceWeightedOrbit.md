# Weyl-weighted local identities imply equality of the finite products

`kpTracePlaces` enumerates the places in `kpSelectedCoverPlaces S`, consisting of the finite places in $S$ and every infinite place. `kpTracePlaceWeyl` combines the local Weyl factors of `KPTraceWeylProduct`. If $S$ contains the finite support of the Weyl factors of a regular semisimple rational matrix, `kpTracePlaces_weyl` gives product one by reindexing `kpTrace_weyl_product`.

`kpTraceOrbitProducts.of_weyl` applies this computation twice. Both quotient functions are based at the rational matrix $x$. Their local integrals carry the Weyl weights of $x$ and $y$ respectively. The theorem assumes the weighted identities for each selected place and every regular right invariant local quotient measure. When $S$ contains both supports, multiplication cancels all weights, without division by orbital integrals.

The theorem assumes two product formulas on representatives with a common factor depending only on the unselected coordinates of the conjugate of $x$. The second projection in `kpTraceAdelicSplit` preserves those coordinates, so restricting this factor to the kernel of simultaneous evaluation supplies the function required by `kpTraceOrbitProducts`. Its `integral_eq` theorem then applies under the topology and measure hypotheses stated there.
