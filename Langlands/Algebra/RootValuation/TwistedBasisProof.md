# A basis and power series coordinates for twisted arcs

`Langlands.RootValuation.twistedBasis` proves `TwistedBasisStatement` from
[`TwistedBasis`](TwistedBasis.md). Let $w$ be a linear automorphism of a
finite-dimensional vector space $V$ over a field $k$, with $w^\ell=1$ for
$\ell>0$. Suppose $k$ contains a primitive $\ell$-th root $\zeta$.
Write $W_j$ for `weightSpace w ζ j`, the space of $v$ satisfying
$\zeta^j wv=v$.

## Constructing a twisted basis

`span_weightSpace_eq_top` starts with the fact that $X^\ell-1$ annihilates
$w$. Mathlib's `Polynomial.X_pow_sub_one_eq_prod` factors this polynomial
over $k$ into the distinct factors $X-a$ with $a^\ell=1$. The proof of
`ker_aeval_prod_le` inducts on the finite set of roots. Each new factor is
coprime to the previous product, so
`Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime` expresses the kernel
of the enlarged product at $w$ as the sum of the two kernels. The empty
product evaluates to the identity, whose kernel is zero.

Since $\zeta^{-1}$ is primitive, each root $a$ is $(\zeta^{-1})^s$ for
some $0\le s<\ell$. The kernel of $w-a\,\mathrm{id}$ is $W_s$. Hence the
union of the $W_s$ spans $V$. In `TwistedBasis.nonempty`, `Basis.ofSpan`
selects a basis from that union. Reindexing it by `Fin n` uses
$n=\dim_k V$, and for each basis vector $b_i$ we choose a shift $s_i$
with $b_i\in W_{s_i}$.

## Coordinates for any twisted basis

Let $c_i$ be the coordinate functional of $b_i$. `TwistedBasis.map_basis`
and `TwistedBasis.repr_map` give
\[
  wb_i=(\zeta^{s_i})^{-1} b_i,\qquad
  c_i(wv)=(\zeta^{s_i})^{-1}c_i(v).
\]
The second identity follows by comparing linear forms on the basis. For
$v\in W_j$, both $\zeta^j c_i(wv)$ and $\zeta^{s_i}c_i(wv)$ equal $c_i(v)$.
If $c_i(wv)\ne 0$, cancellation and primitivity give $s_i=j\bmod\ell$.
Conversely, if all coordinates outside this residue vanish, each coordinate
of $\zeta^j wv$ agrees with that of $v$. This is
`TwistedBasis.mem_weightSpace_iff_repr`. By `Basis.mem_span_image` the same
support condition describes the span of the matching basis vectors, giving
`TwistedBasis.weightSpace_eq_span`.

For a tuple $x$ of base power series, let $u_j$ be `E.expand x j`.
`TwistedBasis.repr_expand` reads off the coordinates of the defining sum
using `Basis.repr_sum_self`, giving
\[
 c_i(u_j)=
 \begin{cases}
 [t^{\lfloor j/\ell\rfloor}]x_i & s_i=j\bmod\ell,\\
 0 & \text{otherwise}.
 \end{cases}
\]
Thus $u_j\in W_j$. At $j=s_i+\ell q$ this gives exactly $[t^q]x_i$
(`TwistedBasis.repr_expand_shift`), proving injectivity. For any twisted arc
$u$, `TwistedBasis.expand_of_mem_twistedArcs` builds $x_i$ with coefficient
$c_i(u_{s_i+\ell q})$ in degree $q$. Expansion recovers $u$ by Euclidean
division at the matching shifts and the support condition elsewhere. This
proves `TwistedBasis.range_expand`.

Finally, $j<\ell N$ is equivalent to $\lfloor j/\ell\rfloor<N$. Hence the
input jet of length $N$ determines all these $u_j$. Conversely each coordinate
of the jet at $(i,q)$ with $q<N$ is recovered at $s_i+\ell q<\ell N$.
`TwistedBasis.truncate_eq_iff` gives the equivalence also for $N=0$.
