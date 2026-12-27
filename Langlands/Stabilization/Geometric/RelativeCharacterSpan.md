# Relative heights and characters after field extension

Arthur, *A stable trace formula III. Proof of the main theorems*, pp. 23–25, uses the places at which the projection $\mathfrak a_{M_v}^{G_v}\to\mathfrak a_M^G$ is an isomorphism. This module derives a character criterion valid for arbitrary field extensions and applies it to the split case.

For a morphism $m:M\to G$ over $F$ and a field extension $K/F$, `relativeCharacters` is the subgroup
$$
S=\operatorname{im}\bigl(X_F(M)\to X_K(M_K)\bigr)
  +\operatorname{im}\bigl(X_K(G_K)\to X_K(M_K)\bigr)
$$
of the group of rational characters of $M_K$. `projectRelative_injective_iff` proves that the relative projection is injective exactly when $X_K(M_K)/S$ is torsion.

Indeed a local height in the kernel kills the second summand by the definition of the relative space and the first by the definition of the projection. If the quotient is torsion, the height vanishes since the additive group of the reals is torsion free. Conversely, a character of infinite order modulo $S$ gives an embedding of $\mathbb Z$ in the quotient. Extend the real homomorphism sending its generator to $1$ to the entire quotient by divisibility of $\mathbb R$, and pull back to the local character group. The resulting nonzero relative height projects to zero.

For connected reductive groups `projectRelative_surjective` supplies the other half of bijectivity. `mem_geometricPlaces_iff_characters` therefore gives the exact finite-place test. It accounts for growth of the ambient character group as well as that of the Levi.

Suppose now that $M$ contains an $F$-split maximal torus $T$. By `maximalTorusBaseChange` its base change stays maximal and it stays split. Characters of $M_K$ are detected by restriction to this maximal split torus, by `characterRestrict_injective_of_characterRestriction`. For each such character, `exists_multiple_on_split_torus` gives a positive multiple of its restriction coming from a character of $M$ over $F$. Injectivity and compatibility with base change give the same equality on $M_K$. Thus the relative projection is bijective, and `geometricPlaces_of_split_maximal` gives all finite places of $V$.
