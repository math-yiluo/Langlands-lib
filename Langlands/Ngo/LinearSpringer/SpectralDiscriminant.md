# The discriminant identity on the geometric disc

`Langlands.Ngo.LinearSpringer.SpectralDiscriminantStatement` is the numerical
identity for a monogenic order in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.6, pp. 45–46.

Let $k$ be algebraically closed of characteristic $p$, let $O=k[[t]]$, and
let $P$ be a monic polynomial in $O[X]$ of degree $0<r<p$ with separable
image over $k((t))$. Write $B=O[X]/(P)$, and write $B^\flat$ for the
normalization in the generic algebra. The quotient by the image of $B$ in
$B^\flat$ is finite dimensional over $k$ and has finite $O$-length. Its length
is equal to its dimension $\delta$ over $k$.

If $s$ is the cardinality of the set `Branch P` of connected components of
$\operatorname{Spec}(B^\flat)$, then

$$ 2\delta + (r-s) = \operatorname{ord}_t(\operatorname{discr} P). $$

The subtraction is in the natural numbers, as `SpectralNormalizationStatement`
gives $s\le r$. The equality is in the extended natural numbers using
`PowerSeries.order` and `Polynomial.discr`. It involves only generic
separability, so ramification and multiple roots after reduction are allowed.
