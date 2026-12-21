# Transport of a coset resolution through parabolic induction

Let $P$ be a parabolic pair of a real reductive group $G$ of inner type,
$H=G^\circ$, and $U$ a normal finite-index subgroup containing $H$.
Write $M$ for the zero Levi of $P$. Suppose $U=H\cup Hc$ where $c$ is
central and belongs to the compact Levi. The cosets may coincide.

`HasComponentCosetModel` expresses the following condition on a coefficient
$\sigma$ for $M$ and a coefficient $\tau$ for the component pair. The map
$M\to G/U$ has a section in the compact Levi. There is an isometric inclusion
$j$ of the space of $\tau$ into that of $\sigma$, with adjoint $r$. Both maps
intertwine the component pair's zero Levi. The compression
$r\sigma(g)j$ vanishes off $M\cap U$, the translates of $jr$ by the section
sum to the identity, and $\sigma(c)j=bj$ for the prescribed scalar $b$.

For unitary $\sigma$ and imaginary parameter $\nu$,
`scalarExtensionInduction_of_componentCosetModel` identifies normalized
induction from $\sigma$ with finite-index induction from $U$ of an extension
of the normalized induction on $H$ from $\tau$ at $\nu$. The extension acts
by $b$ on $c$.

This criterion follows from `IsCosetResolution.scalarExtensionInduction`.
In the compact picture over the identity component, induce $j$ and $r$
pointwise. Their composite on the smaller space is the identity, and the
inner product integral gives adjointness. Every element of $G$ factors into
a compact Levi element and an element of $H$ by compact surjectivity on
components and `exists_identityCompact_mul_zeroLevi`. This reduces vanishing
of the compression to compact Levi translation, where conjugating the
argument preserves Haar measure. For the sum, `ae_componentCompactModel_conjugate`
identifies each translated projection with the corresponding pointwise
coefficient projection. Their sum acts as the identity almost everywhere.
Finally centrality eliminates conjugation of the argument in the action of
$c$, giving the scalar on the included subspace.
