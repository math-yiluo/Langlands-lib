# From the full Killing forms to filled diagonals

`kottwitzKillingDecompositionReduction` proves
`KottwitzKillingDecompositionReductionStatement`. Given the comparison of
the two Killing self-pairings in `KottwitzKillingDecompositionStatement`,
it derives `KottwitzTraceCondition` with the same index and the same
witness to the rank parity.

## Identifying the period coordinates with zero lines

Let $B$ be a symmetric bilinear form over a field of characteristic zero
and $f(x)=B(x,x)$. Then `periods f` is $\ker B$. Indeed, translation by a
period $v$ first gives $B(v,v)=0$ at the origin and then $2B(v,x)=0$ at
any $x$. The converse follows by expanding $f(x+cv)$.

Suppose a linear map $p$ to tuples indexed by $I$ restricts to a bijection
on the periods. For an orthogonal basis with diagonal $a$, let $Z$ be the
set of indices of zero entries. As in `KillingDiagonalIsometry`, pairing
with the $i$-th basis vector gives $a_i x_i$, where $x_i$ is the $i$-th
basis coordinate. Thus the radical is precisely the space of tuples
supported on $Z$. Both $Z$ and $I$ have cardinality equal to its dimension.

`fillPeriods_equiv` chooses a bijection $\sigma:Z\to I$ and forms new
coordinates $t_i(x)$ by keeping $x_i$ off $Z$ and using $p(x)_{\sigma(i)}$
on $Z$. If all the new coordinates vanish, the old coordinates off $Z$
vanish, so $x$ is in the radical. There $p(x)=0$ implies $x=0$. The spaces
have the same finite dimension, so $t$ is an isomorphism. Evaluating the
filled diagonal gives
$$
 \operatorname{filled}(a)(t(x))
   = \sum_{i\in Z} t_i(x)^2 - \sum_i a_i t_i(x)^2
   = \sum_{j\in I} p(x)_j^2 - B(x,x).
$$
Hence the inverse of $t$ carries the function `fillPeriods f p` back to
`filled a`.

## Application to the two Lie algebras

Smoothness and affineness give finite-dimensional Lie algebras. Apply
`TraceDecomposition.fill` with the identity functional, using evenness of
both self-pairings. This gives equal dimensions, period coordinates on
both sides and a decomposition for the corresponding `fillPeriods`
functions. Choose orthogonal bases by `exists_killingDiagonal`. The
dimension equality identifies their lengths. Symmetry of the trace forms
allows `fillPeriods_equiv` on each side, and `TraceDecomposition.change`
transports the comparison to the two filled diagonals.
