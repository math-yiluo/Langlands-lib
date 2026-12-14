# Recovering regular comparisons from large powers

This is a consequence of the regular comparison method of Flicker and Kazhdan, *Metaplectic correspondence* (1986), §§19–20, pp. 84–86. It concerns a single ray at the regular place. `HasKPRayTailComparison` asks for the product trace identity with an auxiliary indicator and one further trace depending on a natural number. For each fixed product of free tests it suffices to have the identity for all sufficiently large natural numbers. The threshold may vary with those tests.

Suppose the additional trace for each positive power is `kpRayMoment`, the sum of that power of the entries in a finite multiset of nonzero complex numbers. Suppose also that the cardinalities have a common bound. `HasKPRayTailComparison.regular` gives `HasKPRegularProductComparison` for each rank at least two by replacing each root $x$ with `kpRayTuple`, the tuple $(x,1,\ldots,1)$. This encodes the ray by the first coordinate of the weight, which is positive at every strictly decreasing weight ending at zero. These tuples need not be Satake parameters.

First replace each free test by a compact open corner unit detecting every nonzero contribution of the original test. The resulting coefficients are nonnegative integers. If the threshold for this product is $N$, evaluating at $Nj$ for each positive $j$ gives a regular weight comparison with pullback degree $N$. The finiteness theorem of `KPFixedCentreRegularRay` shows that only finitely many indices have nonzero coefficient and nonempty multiset, hence the same is true for the original product.

For this finite active set, `hasSum_kpRayMoment` recovers the comparison at every power $k$, including zero. Take the threshold $N$ for the original product. Starting at the zero function, interpolate $x^k$ on the union of active roots by adjoining one root $a$ at a time. Replace $f(x)$ by

$$f(x)+(x^{k+N}-x^N f(x))a^{-N}.$$

This fixes the earlier values and gives $a^k$ at $a$. The induction keeps the comparison for the functions $x^{jN}f(x)$ for every natural $j$, using the given comparison at $k+(j+1)N$. The result at $j=0$ gives precisely the desired moment on every contributing index.
