# Signed roots of the elliptic torus in SL₂

Let $F$ be a field of characteristic zero, $d$ a nonsquare and $E=F(\sqrt d)$.
Write $S=\ker(N_{E/F})$ for the algebraic norm-one torus. The inclusion is
`EllipticSL2.schemeEmbed d`, multiplication in the ordered basis $(\sqrt d,1)$.

`primitive d` restricts the embedding character at the identity embedding
of $E$ to $S_E$. In the description of $(\operatorname{Res}_{E/F}\mathbb G_m)_E$
by its two factors this is the first projection. On the norm kernel the two
coordinates have product one, so this projection is a primitive character.
`Root d` uses the absolute root set of the given inclusion over $E$.
`datum d` is `CoverDatum.ofRoots` for this set, using maximality from
`EllipticSL2.scheme` and the splitting of the norm kernel over $E$.

`SignedRootsStatement` gives the following specialization of T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, American
Journal of Mathematics 148 (2026), §§2, 6.1, especially Definition 6.1.2
(pp. 1277–78). It concerns only the algebraic signed set and requires no
topology.

* The Levi is $M=S$, with identity inclusion of its maximal torus. Its
  complement in the ambient roots is the whole root set. The orbit of each
  root under the image of the geometric normalizer acting on characters of
  $S_E$ in $M_E$ is a singleton. Consequently the orbit sum is that root.
* There is a character coordinate carrying `primitive d` to $1$ and
  identifying the roots with $\{2,-2\}$. This is the rank-one calculation
  for the simply connected group $\mathrm{SL}_2$, where the coroot is
  primitive and pairs with its root to $2$.
* The Galois group has a nonidentity element. Every such element acts by
  negation on the character lattice and by the sign involution on the root
  indices. The labels are the roots themselves. Both indices are symmetric,
  and one root and its opposite exhaust the set.

The last point explains why the symmetric-orbit construction of §3.1.1
applies even though the individual Weyl orbits in the Levi have size one.
