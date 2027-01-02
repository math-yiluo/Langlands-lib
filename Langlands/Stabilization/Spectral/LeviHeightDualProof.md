# Descent of the split trace pairing to parabolic logarithms

`Langlands.Stabilization.Spectral.leviHeightDual` proves
[`LeviHeightDualStatement`](LeviHeightDual.md). Fix a standard parabolic
$P$ with Levi $M$ over the number field $F$ and a closed matrix embedding
$\rho$ of $G$. Write $L$ for the differential of $j:M\to G$ at the identity
and $p:M(F_\infty)\to P(\mathbb A_F)$ for the Levi inclusion with trivial
finite part. Let $H_P$ denote the character logarithm with values in the
real character dual $\mathfrak a_P$.

## A ray of prescribed height

For any $v\in\mathfrak a_P$, `standardPositiveLog` gives a point of the
positive split component of $P$ with logarithm $v$. Lift it to the canonical
positive split centre of $M$ by `exists_canonical_preimage_of_positive`.
Then `exists_smooth_canonicalCentreRay` gives a smooth one-parameter subgroup
$c$ of $M(F_\infty)$ through the identity whose adelic extension stays in
this centre and reaches the lift at time one. Thus $p(c(t))$ belongs to the
positive split component by `map_levi_mem_positiveSplitComponent`.
Applying `characterLog_of_smoothOneParameter` at $t$ and at $1$ shows
that each character logarithm on $c(t)$ equals $t$ times its value at $1$.
Functoriality (`characterLog_map`) gives $H_P(p(c(t)))=tv$.

## From the trace pairing to one linear form

The composite $\sigma=\rho\circ j$ is a closed embedding. By
`tangentKernel_pointTangent` and `Lie.targetMapLinear_comp`, the matrix
of a Levi tangent vector under $\sigma$ equals the matrix of its image
under $L$ computed with $\rho$. Hence `trace_restrict` identifies the
[weighted trace pairings](WeightedFrame.md) exactly,
$$
 B_\sigma(X,Y)=B_\rho(LX,LY).
$$
Both sides take the real algebra trace of the matrix trace. With
$A=c'(0)$ fixed, `traceFunctional` makes $B(Y)=B_\sigma(A,Y)$ a real
linear form by restriction of scalars on the matrix differential and
linearity of both traces.

For each rational character $\chi$ of $P$, let $D_\chi$ denote the
logarithmic differential at the identity of its restriction to $M$.
These restrictions exhaust the rational characters of $M$ by
`characterRestrict_bijective`. Since $c$ lies in the positive image of
the canonical central split torus, the orthogonality clause of
[`splitTrace`](SplitTraceProof.md) gives
$$
 \bigcap_\chi\ker D_\chi\subseteq\ker B.
$$
The real tangent space of $M(F_\infty)$ is finite-dimensional. Thus
`FiniteDimensional.mem_span_of_iInf_ker_le_ker` puts $B$ in the span of
the $D_\chi$. By induction on this span, `transferFromSpan` replaces each
generator $D_\chi$ by evaluation at $\chi$ on $\mathfrak a_P$, preserving
zero, addition and scalar multiplication. This produces a linear form
$\ell$ satisfying $\ell(y)=tB(Y)$ whenever $y(\chi)=tD_\chi(Y)$ for every
$\chi$.

For any smooth one-parameter subgroup $b$ of $M(F_\infty)$, take
$Y=b'(0)$ and $y=H_P(p(b(t)))$. The required identities on characters
follow from `characterLog_map` and `characterLog_of_smoothOneParameter`.
Consequently the same $\ell$ works for every $b$ and every real $t$,
$$
 \ell(H_P(p(b(t))))=t B_\rho(Lc'(0),Lb'(0)).
$$
The construction uses no division by $t$ and includes $v=0$.
