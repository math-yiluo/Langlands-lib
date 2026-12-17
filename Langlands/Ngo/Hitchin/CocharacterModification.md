# Cocharacter modifications on a fixed square

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
p. 72, describes the map from the cocharacter lattice to the components
of the Picard stack for the fiberwise identity component. The proof of
Proposition 5.5.1, p. 98, uses a torus identification at the mark to
interpolate these maps. The construction here gives the local transition
and the resulting homomorphism to components for fixed gluing data.

Let $M,N$ be the character and cocharacter lattices of the root datum
`P`. On the overlap $K$ use a multiplicative identification `ev` of the
group sections with homomorphisms from $M$ to the units of global
functions. For a unit $u$ and a cocharacter $\nu$, `cocharacterTransition`
is the unique section $g$ satisfying
$$
  \operatorname{ev}(g)(\chi)=u^{\langle\chi,\nu\rangle}.
$$
The exponent is the integral perfect pairing `P.toPerfPair χ ν`. Addition
of cocharacters multiplies the sections by the law of powers. The
transition respects changes of charts that pull back character evaluations
along a given map of overlaps. In particular, the map on sections in
`cocharacterTransition_map` may include a change of group identification.

For a marked curve one takes the complement $U$ of the mark, an étale
neighborhood $D$ of it and $K=U\times_X D$ with projections $i,j$.
A parameter $t$ on $D$ cuts out the marked lift $d$ when maps into $D$
annihilate $t$ exactly when they factor through $d$. `CutsOut.pullback`
proves stability of this condition by the pullback universal property.
One takes $u$ to be the restriction of $t$ as a unit on $K$. The
transition construction and `IsCocharacterModification` work for any
unit on $K$. The sign convention for the frames $s$ on $U$ and $r$ on
$D$ is $j^*r=g\cdot i^*s$ for a left torsor.

For an affine flat locally finitely presented commutative group over a
scheme over a field, `existsUnique_cocharacterClass` assumes the gluing
assertion `FppfTorsor.TorsorModificationStatement` and a Nisnevich square.
Choose a modified torsor for each cocharacter. The isomorphism respecting
the specified frames gives independence of this choice on components.
Applying the contracted product map to both pairs of frames multiplies
their transitions. The product thus represents the sum of cocharacters,
which proves additivity by `picardClass_product`. Evaluation on the chosen
torsors gives uniqueness. Surjectivity and comparison across different
squares lie outside this result.
