# Realizing periodic sets with geometric Frobenius

For a finite field $k$ and $\Omega=\bar k$, let $F$ act on geometric points
by precomposition with the spectrum of geometric Frobenius on $\Omega$.
`existsRealization` constructs an étale $k$-scheme whose $\Omega$-points with
this operator realize any set $A$ with a self-map $f$ for which each element
has a positive period. Given a scheme $X/k$, any assignment of geometric
points of $X$ to the elements of $A$ intertwining $f$ and $F$ is induced by
a morphism from this étale scheme. This construction provides the maps from
the origins into both the group and the scheme of cosets.

## Individual cycles

`cycles` uses the ranges of the forward orbits as indices. Periodicity makes
the range unchanged when moving the starting point around the orbit.
Choosing one starting point per range gives a bijection from the sum of the
intervals of indices below the respective minimal periods to $A$.

For a cycle of length $d$, `Langlands.exists_finiteIntermediateField_finrank`
gives $E\subset\Omega$ of degree $d$ over $k$. Its spectrum is étale since
$E/k$ is finite separable. Starting with the inclusion of $E$ into $\Omega$,
`fieldCycle` enumerates the geometric points of this spectrum by successive
applications of $F$ with indices below $d$. Indeed, the embeddings are the
inclusion composed with automorphisms of $E/k$. Mathlib enumerates these by
powers of arithmetic Frobenius, and inversion yields the desired geometric
powers. `fieldPeriod` gives the return at step $d$.

`descend` proves that an $F^d$-fixed point of any $X$ is defined over $E$.
It writes the point as a map from the residue field into $\Omega$ followed
contravariantly by the residue-field point of $X$. Fixedness forces every
image element $z$ to satisfy $z^{|k|^d}=z$. Since $|E|=|k|^d$, the finite
field root criterion in `FiniteFieldTorsorPoint.PointDescent` puts all these
values in $E$. Restriction of the codomain gives the desired point, with the
base equation checked after extending to $\Omega$.

## Assembly

`unionPoints` uses `CoproductFactor.ofConnected` and uniqueness of that
factorization to identify maps from a connected test into the coproduct with
the sum of the maps into its summands. Applying this to the field test
combines the enumerations. Reduction of the exponent modulo the period proves
the equivariance formula at all iterates. For an equivariant assignment to
$X$, descend the starting point on each cycle and use `unionDesc` to assemble
the maps. Equivariance gives the formula on the entire cycle.

When $A$ is finite, `Realization.qc` observes that the étale scheme is
locally Artinian and all its points lift to geometric points. Its underlying
space is therefore finite, hence compact.
