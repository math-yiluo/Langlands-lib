# Why the large exponents determine every weighted power trace

`Langlands.LinearAlgebra.powerTraceEquality` proves
[`PowerTraceEqualityStatement`](PowerTraceEquality.md) over any field $K$.
The proof uses the span argument from the statement page, shifting by the
whole threshold $N$ at once.

## The span of the powers of a unit

Let $a$ be a unit in a finite-dimensional $K$-algebra, and put
$S=\{a^m\mid m\in\mathbb N\}$. In `eq_on_powers_of_tail`, left
multiplication by $a^N$ defines a linear equivalence $e$ of the algebra.
Since $e(a^m)=a^{N+m}$, we have $e(S)\subseteq S$. Thus

$$
\operatorname{span}_K e(S)
= e(\operatorname{span}_K S)
\subseteq \operatorname{span}_K S.
$$

`Submodule.map_span` gives the first equality. The two spans have equal
dimension by `LinearEquiv.finrank_map_eq`, so finite-dimensionality makes
the inclusion an equality. If two linear forms agree on all powers with
exponent at least $N$, they agree on $e(S)$. By `LinearMap.eqOn_span`
they agree on its span, which contains every $a^n$, including $a^0$.

## The two trace forms

Take the product algebra

$$
\left(\prod_{i\in\iota}\operatorname{End}_K(V_i)\right)
\times
\left(\prod_{j\in\iota'}\operatorname{End}_K(V'_j)\right).
$$

Both index types are finite and all the spaces are finite-dimensional,
so this algebra is finite-dimensional. The pair $a=((F_i)_i,(F'_j)_j)$
of underlying endomorphism families is a unit because each automorphism
is bijective. Lean checks this coordinatewise with `Module.End.isUnit_iff`,
`Pi.isUnit_iff` and `Prod.isUnit_iff`.

For a pair $(X,Y)$ the proof uses the linear forms

$$
f(X,Y)=\sum_i c_i\operatorname{tr}(X_i),\qquad
g(X,Y)=\sum_j c'_j\operatorname{tr}(Y_j).
$$

Each summand is a scalar multiple of a trace composed with coordinate
projections. Powers in the product are computed coordinatewise, so
`LinearMap.sum_apply` identifies $f(a^m)$ and $g(a^m)$ with the two
`powerTraceSum` values. The hypothesis gives equality on the shifted
powers, and the span argument gives equality for every natural exponent.
