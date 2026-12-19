# Finite rank from symmetric insertion on double coset representatives

Let $\pi$ be a topologically irreducible unitary representation of
$G$ on a complex Hilbert space and $T$ a bounded operator.
`KPTraceFiniteType` records the following hypotheses on $T$ and
subgroups $D\le K\le G$ with $D$ finite.

* $G=KAK$ for a set $A$ of representatives commuting with $D$.
* $T$ commutes with $\pi(K)$.
* For each $k\in K$, $\pi(k)T$ is a linear combination of the
  operators $\pi(d)T$ for $d\in D$.

If in addition
$$
 T\pi(a)T\pi(b)T=T\pi(b)T\pi(a)T\qquad(a,b\in A),
$$
then `KPTraceFiniteType.finite_range` puts the range of $T$ in a
finite-dimensional subspace. Consequently `KPTraceFiniteType.traceClass`
gives the trace-class property. This extends the operator argument of
`KPTraceSphericalSmoothing` to allow a finite span of translates in
place of invariance under translation. The intended application takes
$K$ over a maximal compact subgroup and $D$ over diagonal signs.

## Proof

Expanding $\pi(k)T$ on the left and $T\pi(k)$ on the right shows that
$T\pi(a)T$ commutes with $\pi(K)$ for $a\in A$. Writing $g=kbl$, move
$\pi(k)$ and $\pi(l)$ past this compression. Thus the symmetry remains
valid with $b$ replaced by $g$. The coefficient closure lemma of
`KPTraceSphericalSmoothing` then allows any bounded operator in place
of $\pi(g)$.

If $T$ is nonzero, fix $v$ with $Tv\ne0$. Substitute the rank-one map
$y\mapsto\langle Tv,y\rangle x$ in this extended identity and evaluate
at $v$. This shows $T\pi(a)T$ is a scalar multiple of $T$, with scalar
independent of $x$. In particular $T\pi(kal)Tv$ lies in the span of
$\pi(D)Tv$, since $T\pi(kal)T=\pi(kl)T\pi(a)T$. The span of
$\pi(G)Tv$ is dense by irreducibility. Continuity of $T$ and closedness
of the finite-dimensional target span give the asserted range bound.
