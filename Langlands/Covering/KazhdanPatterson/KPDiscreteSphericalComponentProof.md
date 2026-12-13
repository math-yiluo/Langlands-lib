# Sphericity of the local components of a nonzero subspace

`kpDiscreteSphericalComponent` proves
[the almost-everywhere sphericity statement](KPDiscreteSphericalComponentStatement.md).
The proof uses the continuity of the right action, the neighborhoods of the
identity in the adelic cover and compact open subgroup averaging.

## A vector and its local averages

`fixedVectors_ne_bot_of_near_invariance` treats a continuous isometric
action $R$ on a complex Hilbert space, a compact open subgroup $L$ and a
nonzero vector $w$ with $\|R(g)w-w\|\leq \|w\|/2$ throughout $L$.
Suppose $w$ lies in the closure of the sum of intertwiner images from a
smooth representation $\pi$. If $\pi^L=0$, the integrated action of the
indicator of $L$ on $\pi$ vanishes because its image consists of fixed
vectors. The [intertwining identity](../../TraceFormula/IsotypicTrace/OccurrenceClosure.md)
then makes the corresponding bounded operator on the Hilbert space vanish
on each intertwiner image. Its kernel is closed, so it kills $w$. Thus
for Haar measure $\mu$,

$$
\mu(L)\|w\|=\left\|\int_L (R(g)w-w)\,d\mu(g)\right\|
\leq \mu(L)\|w\|/2.
$$

This contradicts positivity and finiteness of the measure of $L$.

## The common exceptional set

Choose one nonzero $w\in X$. By `continuous_kpL2RightAction_orbit` the
strict version of the norm bound defines an identity neighborhood in the
adelic cover. The [adelic level neighborhood lemma](AdelicLevelNeighborhoods.md)
gives a finite set of places such that any family in the lifted levels
trivial on this set maps into the neighborhood. Apply it to families
supported at a single place outside the set. Restricting to finite places
and excluding finitely many more ensures tameness and openness of the
lifted level.

At each remaining place `isCompact_kpLiftedLevel` restricts the local
projection to the lifted level. It is an open embedding because the level
is open, the projection is a local homeomorphism and the lifts have fixed
central coordinate. Its image is the integral linear group, compact by
compactness of the local ring of integers. Transport by the prescribed
homeomorphism therefore gives a compact open subgroup in twisted
coordinates. The twisted adelic embedding is the local embedding composed
with the inverse change of coordinates, so the bound for $w$ holds on
this subgroup as well.

Finally the density clause of `IsKPL2RightTranslationIsotypic` puts $w$
in the required closure, since each intertwiner with image in $X$ is also
an intertwiner into the full Hilbert space. Applying the averaging lemma
proves nonvanishing. The choices of splitting topology and smooth
representation enter only after the finite set has been fixed.
