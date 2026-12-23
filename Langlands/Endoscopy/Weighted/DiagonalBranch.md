# Frobenius on the formal branches of the diagonal pencil

For either rational chart of the pencil, a `FibrePoint` is a point $o$
of its split chart over $K$ with parameter value zero. Restricting the
formal expansion at $o$ to the descended ring gives `series`, a
$k$-algebra map to $K[[X]]$. It sends the parameter to $X$. Its
coefficient of order $j$ is the $k$-linear map `atOrder j`, which for
$j=0$ recovers evaluation at $o$.

Suppose $o,o'$ are such points, $\sigma\in\operatorname{Gal}(K/k)$,
and $\xi$ is a deck element. Assume that applying $\sigma$ to the
value of a split function at $o$ equals evaluating at $o'$ after
semilinear transport by $\sigma$ and deck action by $\xi$. Then for
every descended function $x$ and every $j$,
$$
 \sigma([X^j]\operatorname{series}_o(x))
 = [X^j]\operatorname{series}_{o'}(\xi x).
$$
Indeed, the two resulting maps on the split chart agree on the base
field and the parameter, and have the same constant terms by the
hypothesis on points. Uniqueness in `DiagonalExpansion` identifies
them, and semilinear transport fixes $x$.

The pure deck identity follows by taking $\sigma=1$. At the chosen
marked point `frobenius_atOrder` applies the calculation of the
constant point in `DiagonalFibres`. For arithmetic Frobenius the
multiplier is the primitive generator on $y=1$ and the identity on
$x=1$, in every order.
