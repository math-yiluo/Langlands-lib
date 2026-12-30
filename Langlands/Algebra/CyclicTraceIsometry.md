# Isometries between cyclic trace forms

The calculation uses `CyclicTrace.Model.trace_equiv` and
`CyclicTrace.Model.trace_square` to compare a cyclic model of parameter $c$
with a second model for the same $L/K$, generator and degree, of parameter $1$.

`scale` multiplies $X_i$ by $c$ when $0<2i<d$. It fixes the coefficient at
zero and hence preserves the linear trace. For $i+k=d$ and $i\ne k$,
exactly one coefficient gets the scalar, which passes through both the
Galois action and the field trace. This matches the terms in the double
sums. In odd degree this suffices, giving `odd_isometry`.

In degree $d=2m$, the middle coefficient is unchanged by scaling. Use
`exchange` to swap it with a supplementary $L$-coordinate $y$. Subtract
the two double sums and discard all terms except $(m,m)$ by `term_match`.
The remaining difference is
$$
 c\operatorname{Tr}_{L/K}(X_m\sigma^m(X_m))
 -\operatorname{Tr}_{L/K}(y\sigma^m(y)).
$$
Moving the last term to the first side gives the stabilized equality of
`even_isometry`. This argument needs only the two cyclic models. The
non-norm property of the first parameter is a separate division-algebra
argument.
