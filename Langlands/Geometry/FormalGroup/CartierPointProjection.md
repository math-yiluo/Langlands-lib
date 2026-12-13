# Projecting a point to a primitive covector

Let $k$ be a perfect field of characteristic $p$ for a prime $p$, let $A$
be a finite-dimensional commutative and cocommutative $k$-bialgebra, and
write $D$ for its convolution dual. For $a:A\to C_p(k)$ with projectable
series $X$ in $C_p(D)$, `projectPoint` gives a primitive Witt covector over
$D$. This construction combines `CartierPointSeries` with the Artin–Hasse
projection of `CartierSeriesProjection`.

By `projectable_pointSeries` it suffices that $a$ have constant coefficient
the counit and that a $p$-power convolution power of $a$ be the identity.
Indeed, the series realization preserves products and the unit, and $D$ is
Noetherian since it is finite-dimensional. `CartierSeriesTorsion` then
supplies the required bound on small coefficients.

The coproduct of $X$ equals the product of its images under the two tensor
inclusions. Applying the projection turns this product into addition and
commutes with coefficient maps, giving precisely the primitive condition.
The same two properties show that projection takes convolution to addition,
the identity to zero, and precomposition by a bialgebra map to the map
induced by its dual.

`projectPoint_dilate` identifies substitution $T\mapsto T^p$ with
Verschiebung. `projectPoint_scale` identifies scaling by the weights of
compatible roots $r_{i+1}^p=r_i$ with multiplication by the Teichmüller
lift of $r_0$. For an allowed exponent $q=m/p^i$ the weight on $D$ is the
scalar image of $r_i^m$. Both identities follow coefficientwise from the
corresponding series identities in `CartierSeriesProjectionOperators`.
Finally `projectPoint_frobenius` applies when a second point $b$ satisfies
$$
[T^q]b(x)=([T^q]a(V_A x))^p
$$
for every $x,q$. By the pairing formula for `coordinateVerschiebung`, these
are the evaluations on $x$ of the $p$th powers in $D$ of the coefficients
of $X$. Coefficient Frobenius therefore induces Witt covector Frobenius
after projection.
