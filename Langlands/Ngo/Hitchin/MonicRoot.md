# Schemes of roots of monic polynomials

The local equation in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.4.1 (p. 59), is monic in the coordinate of the twisting line. To compute
the rank of the resulting map, `RootPresentation` isolates the relevant
universal property for a polynomial $P$ over $R=\Gamma(Y,\mathcal O_Y)$.
It consists of conditions on a map $p:X\to Y$ and a global function $t$ on
$X$. The function satisfies the equation pulled back to $X$. For any test
scheme $T$ over $Y$, every root on $T$ comes from a unique map to $X$ over
$Y$ pulling $t$ back to that root.

`RootPresentation.isPullback` identifies $X$ with the base change of
$\operatorname{Spec}(R[T]/P)$ along $Y\to\operatorname{Spec} R$. Indeed,
the equation supplies the homomorphism from `AdjoinRoot P` to the global
functions of $X$. Given compatible maps into the affine root scheme and
$Y$, the image of the adjoined root is a solution by functoriality of
evaluation. The lifting condition produces the desired map to $X$.
Compatibility on scalars and the value of the root determine the map to
the affine scheme, and uniqueness follows from the same two data on $X$.

For monic $P$, its quotient algebra has the power basis with exponents less
than the natural degree. This makes the affine map finite and flat, and its
rank at every prime equals the size of this basis. Pulling back the map and
its rank gives `finite`, `flat` and `finrank` for the original presentation,
without an affineness hypothesis on $Y$.
