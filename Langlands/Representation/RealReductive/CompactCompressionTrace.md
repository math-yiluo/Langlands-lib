# Recovering coefficients from a compactly averaged trace

This module gives an elementary finite-dimensional step toward coefficient
bounds of the kind used in Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorems 12.23 and 12.26(a), printed pp. 456 and 460–462.
The argument here derives a transfer principle for an arbitrary weight
with compact translation bounds. It uses no special character formula.

Let $\pi$ be an irreducible continuous Hilbert representation of a topological
group $G$. On a compact subgroup $K$ take a continuous complex weight $a$
and a Borel probability measure $\nu$. Suppose the operator
$P=\int_K a(k)\pi(k)\,d\nu(k)$, defined on each vector, has finite rank.
Let $W:G\to\mathbb R$ satisfy `HasCompactTranslateBounds`.
The theorem `CompactCompression.coefficient_bound` shows that an estimate
$|\operatorname{tr}(P\pi(g))|\le C W(g)$ with $C\ge0$ implies
$|\ell(P\pi(g)Px)|\le C' W(g)$ for each vector $x$ and continuous complex
linear functional $\ell$, with some $C'\ge0$ depending on them.
There is no unitarity hypothesis or idempotence condition on $P$.

## Compression and irreducibility

Factor $P=ip$ through its range $V$, with $p$ surjective and $i$ injective.
The definition `matrix` gives $M(g)=p\pi(g)i$. For nonzero $V$, if a subspace
$U$ is invariant under every $M(g)$, its inverse images under all $p\pi(g)$
intersect in a closed invariant subspace containing $iU$. If the intersection
is zero, injectivity gives $U=0$. Otherwise it is the entire Hilbert space,
and surjectivity at the group identity gives $U=V$. The finite-dimensional
algebra generation lemma `Plancherel.FiniteMatrixOpenness.adjoin_eq_top_of_irreducible`
now gives the full endomorphism algebra (`adjoin_matrix`).

## Propagating the bound

`TraceBound` asks for the same type of bound on $\operatorname{tr}(TM(g))$.
The identity insertion works by the trace identity for finite compressions.
Expanding the diagonal in an orthonormal basis and commuting continuous linear
functionals through the integral proves `trace_mul_matrix`, namely

$$
\operatorname{tr}(TM(h)M(g))=\int_K a(k)\operatorname{tr}(TM(hkg))\,d\nu(k).
$$

For fixed $h$ the translations $hk$ run through a compact set. Bounding the
integral using $\|a\|_\infty$ and compact translation control thus carries the
estimate from $T$ to $TM(h)$. Induction in the generated algebra shows that
right multiplication by any element preserves the estimate. Addition uses
the triangle inequality and scalar multiplication costs the scalar's modulus.
Starting with the identity proves `traceBound_all`.

Finally insert the rank-one map $v\mapsto\ell(iv)px$. The rank-one trace
formula gives precisely $\ell(P\pi(g)Px)$. When $V=0$ the coefficient
vanishes directly.
