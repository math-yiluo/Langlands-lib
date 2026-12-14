# The two projections of a pair of Cartier points

Let $T$ be a finite commutative group scheme killed by a power of $p$ over a perfect algebraically closed field $k$ of characteristic $p$. Take normalized Cartier series points $a$ on $T$ and $b$ on its Cartier dual. `PointNormOne` asks that for each family of compatible scalings whose Teichmüller sums vanish at all depths, the scaled points have convolution product one.

Suppose $a$ satisfies `PointNormOne`. Project $a$ to its covector on the dual and evaluate at $b$. In the other order, project $b$ to a covector on the double dual, apply `primitiveBidual` and evaluate at $a$. If the two resulting covectors have diagonal expansions supported in a common finite square, `point_transpose` says their matrices are transposes.

This is a consequence of the finite series comparison applied to evaluation on the Hopf dual. The first nested series comes from mapping the coefficients of `pointSeries` for $a$ through the dual coordinate identification and then $b$. The convolution norm identity descends to `NormOne` for this series by multiplicativity of `pointSeriesHom` and the coefficient formula for scaling. The other nested series uses $b$ followed by biduality and $a$. Its iterated coefficients are those of the first series with the exponents exchanged, since the Hopf bidual map is evaluation on linear forms. Both series are projectable by the group exponent bound, and projection commutes with the coefficient maps.

The proof reconstructs the first series by `squareProduct` using its projection and norm. Transposing the iterated coefficients therefore gives the second series as the nested product for the transposed matrix. Projecting it and using `squareSum_injective` proves the assertion.
