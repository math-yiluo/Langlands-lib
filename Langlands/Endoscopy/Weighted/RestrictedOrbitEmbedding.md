# Pulling back the orbit embedding

This derived construction for a covering Levi is motivated by the normalization comparison in Mœglin–Waldspurger I.6.3 (13), p. 164. It relates the change of Lie splitting to the change of the group pinning.

Let $\iota:S_0\to S$ underlie a `LieSplitting.Restriction`, with offset $u$ in the stabilizer. Let $\phi:J\to J_1$ underlie a `PinnedTorus.CoverExtension`, and use an orbit embedding $i$ for the larger groups. A `Pullback` provides an equivariant map $k:S_0\to J$ with $\phi k=i\iota$ on groups. It requires that every point mapping into the larger covering torus lie in the smaller covering torus, and that locally constant cochains be regular in the smaller complex.

For each smaller stabilizer point $a$, its image $k(a)$ belongs to the smaller torus by the preimage property. Uniqueness of its coordinate gives a homomorphism commuting with Galois. Applying $\phi$ and using injectivity of the larger torus inclusion identifies the mapped coordinate with the larger coordinate of $\iota(a)$. Since the map in degree one is the identity, the smaller differential kills this coordinate as well. This constructs `embedding` for the restricted splitting. The choice of character and leading unit for that orbit does not enter the construction.

For `relativeMap`, conjugation of the normalizer by $u^{-1}$ cancels against the right factor $u$ in the new conjugator. The coroot product agrees by the coordinate identity. The discrepancy of conjugators changes by left multiplication by the based torus image of the coordinate of $u$. This coordinate is in the kernel of the differential, so the point in degree one is unchanged. These identities give a `RelativeCoverMap`, including its boundary parameter.
