# Normalizing the Bruhat count

Let $G$ be connected reductive over a finite field $k$ of order $q$.
Write $i:S\to G$ for a maximal split torus, $\nu$ for a generic
cocharacter, and $Z$ for a representative of the torus centralizer.
Write $N$ for `positiveRootDimension`, the total dimension of the
positive relative weight spaces, and $L(w)$ for `weightedInversionNumber`.
Then `normalized_bruhatOrder` gives
$$
\frac{\#G(k)}{q^{\dim G}}
=\frac{\#Z(k)}{q^{\dim Z}}\sum_{w\in W} (q^{-1})^{L(w)}.
$$
The dimensions are Lie dimensions. The formula does not require $Z$ to
be a torus.

The [positive weight description of the tangent space](../Dynamic/CommonTorusIntersectionDeterminants.md)
identifies the Lie dimension of the dynamic unipotent subgroup with $N$.
Indeed, one may discard zero weight spaces from the positive region and
sum the dimensions of the remaining independent subspaces.
[Opposite weight spaces have equal dimension](../Dynamic/RootSystemDeterminantRestriction.md),
so negating $\nu$ leaves $N$ unchanged. Applying the
[signed dimension identity](../Lie/SignedDynamicDimension.md) gives
$\dim G=2N+\dim Z$ because the [generic centralizer](GenericCentralizerProof.md)
is the centralizer of $S$.

Move $-\nu$ into the dominant chamber by a
[normalizer point](DominantChamberMove.md). The inverse Weyl class $u$
of this point takes every positive root to a negative one, since the
cocharacter is generic. Thus $u$ reverses signs on all relative roots.
The inversion sets of $uw$ and $w$ partition the positive roots, giving
$L(uw)+L(w)=N$.

In the [Bruhat count](BruhatOrderProof.md), substitute the
[parabolic order](../Lie/DynamicPointCount.md) $q^N\#Z(k)$. Reindex by
left multiplication by $u$ and divide by $q^{2N+\dim Z}$. The two
dimension identities give the formula term by term.
