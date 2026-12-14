# The two power double cosets on a spherical subrepresentation

`KPRankTwoTamePowerActionStatement` is an internal local input for relating
`KPTraceCoverData.tameParameter` to the principal series parameters of
`KPOutsidePrincipalEmbedding`. The input concerns arbitrary local models.
It does not require an automorphic realization.

Take a nonarchimedean local field of characteristic zero containing a primitive
$n$th root of unity with $|n|=1$. The cocycle on the diagonal has the
rank-two twist-zero formula for the Hilbert pairing or its inverse. Use a
normalized integral splitting, write $U$ for its lifted compact subgroup and
fix a faithful coefficient character. Let $L$ be an irreducible admissible
genuine smooth representation with $L^U\ne0$, embedded in the normalized
principal series for $P$. The induction can be reducible. Write $q$ for the
residue cardinality, $\varpi$ for the uniformizer of `LocalFieldData.ofInstances`
and $z_i$ for `P.rankTwoParameter` evaluated at $\varpi$.

For $a=(\varpi,1)$ and $a=(\varpi,\varpi)$ take the indicator of the
$U$-double coset of the section at $\operatorname{diag}(a^n)$, divided by
$\mu(U)$ for the chosen Haar measure and multiplied by $m(a^n)/m(a)$.
Here $m$ is `kpDiagonalHalfModulus`. The assertion gives the respective
actions on every vector of $L^U$ by the scalars
$$
 \sqrt q\,(z_0+z_1),\qquad z_0z_1.
$$
If $L$ is unitarizable, it also asserts $|z_0z_1|=1$ and
$z_0z_1\overline{(z_0+z_1)}=z_0+z_1$.

The normalization comes from [the standard tests](KPCoverStandardTest.md)
and the [ordinary rank-two Satake formulas](KPRankTwoSatakeMoments.md).
The first scalar corresponds to $T_1$ before its division by $\sqrt q$.
The second corresponds to the central scalar power. The Hermitian conditions
express compatibility with adjoints, including the inverse central translation.
[The spherical embedding](KPRankTwoSphericalEmbedding.md) gives the unramified
power characters. Identifying their values with the scalars of these actual
compactly supported tests and verifying the adjoint relations are the content
of the statement. This module does not prove them.
