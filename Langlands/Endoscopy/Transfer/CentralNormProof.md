# Proof of the central norm criterion

`centralNorm` proves [CentralNormStatement](CentralNorm.md) for the
[geometric norm chart](../SimultaneousTransfer/GeometricNorm.md).
The norm takes values in $H(\overline F)$. For the translation results
one also fixes a rational central auxiliary point $w$ and assumes
`Linked`, meaning that its projection becomes the norm of $z$ over
$\overline F$.

## Lift to the pinned torus

For a rational central point $z$, use `center_baseChange` and the subgroup
membership criterion `HomScheme.mem_baseChange_basePoints_iff` to see that
its extension $\bar z$ to the algebraic closure is still central. Indeed,
the point before applying the pullback equivalence is the restriction of
$z$ along the base map. Then $\bar z$ centralizes the pinned source torus.
By `maximalTorusCentralizer` it belongs to the image of this torus.
The inclusion is a closed immersion, so its map on points is injective.
The unique torus lifts therefore preserve the identity and multiplication.
Composing the resulting homomorphism with the norm chart's torus map and
the target inclusion gives the required homomorphism. The unique lifts
identify its graph with `Image`, which proves uniqueness.

## Translation

For a linked pair $(z,w)$, the auxiliary projection $u$ of $w$ is central by
`center_le_comap_of_flat_surjective_hom`, using flatness and surjectivity
of the quotient. Let $t$ be the torus lift of
$\bar z$. In a witness to the geometric relation, multiply the torus
parameter by $t$ and retain both conjugators. The two central points
pass through twisted conjugation by `rationalTwist_conj_mul`. Applying
the same argument to $t^{-1}$ gives the converse.

Central multiplication preserves the adjoint action, so
`RegularModel.ofAdjointAt` transports regular models in both directions.
In `Strong`, a geometric source witness $p$ for $\delta$ gives the
witness $\bar z p$ for $\bar u\delta$. Conversely a witness $q$ for
$\bar u\delta$ gives $\bar z^{-1}q$ for $\delta$. This proves the
equivalence even when the row has no rational source match.

The auxiliary projection preserves products, so the equivalence for
`Strong` gives the row equivalence. The [rational matching locus](../SimultaneousTransfer/MatchingRows.md)
requires row membership, a regular source model and the norm relation.
Each of these three conditions is preserved and reflected by translation.
In [nonarchimedean compatibility](../GeometricTransfer/CentralCompatibility.md)
this supplies the `strong` and `locus` fields. The `relative` field is
exactly the stated bifactor identity, giving both implications.

## Archimedean multipliers

With no rational pairs, take the unit homomorphism. Otherwise fix a pair
$x$. For every monoid element $i$, use
[`ArchIntegrals.Central.exists_compatible`](../GeometricTransfer/ArchCentralMatching.md)
to obtain $a(i)$ from invariance of factor ratios. Translating first by
$j$ and then by $i$ gives the same pair as translating by $ij$. Hence

$$a(ij)b(x)=a(i)a(j)b(x).$$

Cancellation in $\mathbb C^\times$ proves multiplicativity, which also forces
the identity to go to one. Evaluating any other compatible multiplier
on the same $x$ and cancelling $b(x)$ gives uniqueness.
