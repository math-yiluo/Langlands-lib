# Counting the rational Bruhat decomposition

The theorem `bruhatOrder` proves [the weighted Bruhat order
formula](BruhatOrderStatement.md) for a connected reductive group $G$ over
a finite field $k$. Write $q=\#k$ and let $P$ be the dynamic parabolic for
the chosen generic cocharacter.

## The partition

For each relative Weyl group element $w$, choose a rational normalizer
representative $n_w$ of $w^{-1}$. The [rational Bruhat
decomposition](RationalBruhatProof.md) gives coverage by double cosets
and the criterion that a representative belongs to another representative's
double coset exactly when their Weyl classes agree. Hence the sets
$D_w=P(k)n_wP(k)$ cover $G(k)$, and any two that meet have equal indices.
The projection from the disjoint union of the $D_w$ to $G(k)$ is a
bijection. Taking cardinalities gives the sum over $w$.

## Each summand

Write $U$ and $V$ for the unipotent groups for the cocharacter and its
negative. Set $C_w=n_w V n_w^{-1}\cap U$. By the
[Bruhat cell theorem](BruhatCellProof.md), the parametrization from
$C_w\times P$ is an immersion with image on rational points equal to
$D_w$. In this identification the representing parabolic scheme has
rational points canonically equivalent to the parabolic subgroup of
$G(k)$. Monicity gives injectivity, and the categorical product identifies
points of the source with pairs. Thus
$$
\#D_w=\#P(k)\,\#C_w(k).
$$

The [affine space theorem](BruhatCellAffineSpaceProof.md) gives a split
series for $C_w$ of length equal to its smooth relative dimension.
The identity point ensures that the scheme is nonempty, so this dimension
agrees with the [sum of inverted weight dimensions](BruhatCellDimensionProof.md).
The character action there is that of $n_w^{-1}$, hence of $w$.
The [split series point count](SplitSeriesPointCount.md) now gives
$\#C_w(k)=q^{L(w)}$. Factoring $\#P(k)$ out of the sum proves the formula.
