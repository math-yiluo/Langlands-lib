# A proper action and the polarized cap model

This statement combines the projective case of the freeness argument
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition
7.5.1 and Corollary 7.5.4 (pp. 122–124), with a prescribed complement
to the radical as used in §7.7 (p. 130). The formulation uses the trace
on the whole geometric fibre.

Let $K$ be algebraically closed of positive characteristic different
from the prime $\ell$. Let $G/K$ be proper, smooth of dimension $d$,
geometrically connected and commutative. Assume that each ample line
bundle on $G$ admits a Tate trivialization with nonzero $d$-th power
of its first Chern class. Let $G$ act on a proper $K$-scheme $M$
equipped with an ample line bundle. For every $K$-point of $M$ assume
the scheme stabilizer finite.

Use a scheme $X$, a strictly henselian local spectrum $Y$, both with
Noetherian underlying spaces, and maps
$\operatorname{Spec}K\xrightarrow h Y\xrightarrow g X$. Assume fibre
functor comparisons at the closed point of $Y$ and at $x\in X$ as in
`GeometricCapImageStatement`, with tensor compatibility for the
comparison along $g$. Fix a bounded constructible action
$c:H\otimes A\to A$ on $X$ and a coefficient pairing $\omega$ on
its degree $-1$ homology sheaf $\mathcal H^{-1}H$.

Take a map $l$ from `fiberHomologyComplex` of $G$ to $h^*g^*H$.
With a natural degree $-1$ identification at the closed point of $Y$,
let $j:V\to T$ be `geometricCapMap` for $l$, where $V$ is the first
homology of $G$ and $T$ is the degree $-1$ stalk of $H$ at $x$.
Assume a radical projection $p:T\to V$ for $\omega$ such that $pj$ is
bijective. Require `RealizesActionTrace` for the pulled action on
$h^*g^*A$ precomposed with $l$ on its first factor. In particular this
identifies $h^*g^*A$ with compact cohomology of $M$ and realizes the
trace operators for the action using classes from the homology
complex of $G$.

Then $V$ is finite-dimensional of dimension $2d$, and there is a
radical projection $q:T\to V$ with `HasCapProductModel` for $c$ at
$x$. This conclusion concerns a single stalk. The trace realization,
the complement and the ample nonvanishing are hypotheses.
