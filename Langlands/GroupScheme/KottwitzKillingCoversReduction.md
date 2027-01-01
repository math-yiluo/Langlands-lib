# Reducing the local Killing comparison to simply connected covers

`Langlands.GroupScheme.kottwitzKillingCoversReduction` proves
`KottwitzKillingCoversReductionStatement`. It assumes the factor comparison
`KottwitzKillingCoversStatement` for a quasi-split simply connected group
and an anisotropic inner form. It deduces the local trace decomposition
of the ambient Killing forms in `KottwitzKillingDecompositionStatement`.

Write $H$ for the original group and $G$ for its quasi-split model. Choose
a maximal split torus $T$ of $H$. By `IsSplitTorus.exists_cocharacter_centralizer`
there is a cocharacter $j$ of $H$ through $T$ with centralizer $N=Z_H(T)$.
Apply `innerCocharacterTransfer` using a rational geometric Borel of $G$.
This gives a cocharacter $i$ of $G$ and a local identification over a finite
Galois extension matching $i$ with $j$. Its discrepancies are inner by
points of $M=Z_G(i)$. Both centralizers are connected reductive.

`innerCentralizerCenter` gives the restriction of this identification to
$M$ and $N$, identifies their full scheme-theoretic centers over the base
field, and equates the two ambient Killing pairings there. Use the resulting
isomorphism to present both centers by one group $Z$.

Let $A$ and $B$ be the simply connected covers of the derived groups of
$M$ and $N$, respectively. By `splitCentralizerRank` and `derivedCoverRank`,
$A$ is quasi-split and the split ranks satisfy

$$
  r(G)=r(A)+r(Z), \qquad r(H)=r(B)+r(Z).
$$

`KillingCovers.rank_le_center` factors the closed embedding of $T$ through
$N$ and then through $Z$ by centrality. The factor is closed, so the split
rank of $Z$ is at least that of $H$ by maximal split torus conjugacy.
`KillingCovers.rank_cancel` deduces $r(H)=r(Z)$ and then $r(B)=0$.
Cancellation is legitimate in the extended naturals since the dimension of
the Lie algebra of $H$ bounds its split rank.

The discrepancies restrict to inner discrepancies on the centralizers.
`innerDerivedCover` lifts their local identification to $A$ and $B$ over a
further finite Galois extension. Composing the two compatibility equalities
on test schemes gives the square for the maps $A\to G$ and $B\to H$.
`KillingCovers.injective` uses the bijective differential of the covering
isogeny in characteristic zero and injectivity for the two inclusions.
`KillingCovers.finrank_eq` compares the ambient Lie dimensions by extending
scalars to the first Galois field and using the induced group isomorphism.

Apply the assumed comparison, writing $A$ and $B$ as products and obtaining
indices $r_t$ summing to $r(A)$. Precompose the covering maps with the
product isomorphisms. The common center comparison and these factor
comparisons now give the desired trace decomposition by
`kottwitzKillingCentralizers`. The rank identities give
$r(G)-r(H)=\sum_t r_t$ in the integers, so the parity clause holds with
correction term zero.
