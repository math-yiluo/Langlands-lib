# Generic mixedness of the dual in projective space

`projectiveMixedDual` proves `ProjectiveMixedDualStatement`. It uses the
coordinate argument and the finite-complement step of Deligne, *La
conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §§6.1.6–6.1.8,
pp. 244–245, in a formulation for Verdier duals.

Fix a finite field $k$, a prime $\ell$ invertible in $k$ and an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$. All schemes here are
separated and of finite type over $k$. A mixed neighbourhood of a point
is an open containing it on which the restricted complex admits some
upper weight bound for $\iota$.

For a quasi-compact open immersion $j:U\to X$ and $x\in U$, pull a mixed
neighbourhood of $j(x)$ for $K$ back along $j$ to get one for $j^*K$ at $x$.
Conversely, an open of $U$ is isomorphic to its image in $X$, and the
pullback composition comparison transports mixedness to this image.
Verdier duality identifies $DRj_!L$ with $Rj_*DL$, whose pullback by $j$
is $DL$. This proves the comparison for an extension by zero. The open
restriction comparison in `mixedFiniteComplement` also identifies the
local condition for $DK$ with the one for $D(j^*K)$.

Induct on the number of homogeneous coordinates, allowing the integral
base $S$ to vary. Let $p:\mathbf P(N;S)\to S$ be the projection, $K$
a mixed complex on this projective space and $E$ the closed set where
$DK$ has no mixed neighbourhood. On the standard chart at $i$, take any
affine coordinate $r$. By `projectiveCoordinates`, projection to $r$
factors through an open immersion of that chart into projective space
with one fewer homogeneous coordinate over $\mathbf A^1_S$. Restrict $K$
to the chart and extend by zero along this immersion. Pullback preserves
the upper weight bound by `finiteWeightDetection`, and extension by zero
preserves mixedness by `weilMixed`. The induction hypothesis gives a
neighbourhood of the generic point of $\mathbf A^1_S$ over which the new
dual is locally mixed. The open comparisons show that every point of $E$ on this chart
projects outside this neighbourhood.

The second part of `projectiveCoordinates` now gives finiteness of the
generic fibre of $E$. For an empty index set there are no charts to
check. For a singleton the chart has no affine coordinates, so the
avoidance condition is again vacuous.

Since $p$ is proper, $S$ integral and $K$ mixed, `mixedExceptionalFiber`
turns finiteness of this generic fibre into emptiness. Properness also
makes $p(E)$ closed. Its complement is an open containing the generic
point of $S$, and $DK$ has a mixed neighbourhood at each point over
that open.
