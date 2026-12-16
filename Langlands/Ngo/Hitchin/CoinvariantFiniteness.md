# Fixed vectors and finite component quotients

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.10.3 (p. 72)
identifies the components for the neutral centralizer model with the
coinvariants of the cocharacter lattice. The finiteness test of §4.10.5
(p. 73) enters the stratification in §5.4.7 (p. 97) through fixed vectors.
`CoinvariantFinitenessStatement` gives the algebra involved in this test.

Let $G$ act on a finite free abelian group $M$ and let $H\le G$ be finite.
`latticeAction` is the action on $M$ and `toralAction` is the action on
$k\otimes_{\mathbb Z}M$. For the cocharacter lattice of a split torus the
latter is the usual model of its Lie algebra.

The statement gives
$$
  M_H\ \text{finite} \quad\Longleftrightarrow\quad M^H=0.
$$
The norm $\sum_{h\in H}h$ factors through $M_H$ with values in $M^H$.
Following this norm by projection to coinvariants, or preceding it by
projection on invariant vectors, gives multiplication by $|H|$ on the
respective groups. One can thus use torsion freeness of $M^H$ and finite
generation of $M_H$ for the two implications.

For every field $k$, vanishing of $(k\otimes M)^H$ implies finiteness of
$M_H$. Indeed a nonzero integral fixed vector can be made primitive by
dividing out the common factor of its coordinates, since $M$ has no
torsion. The primitive vector survives in every characteristic. Conversely,
when $|H|$ is invertible in $k$, a zero integral norm extends to the zero
operator on $k\otimes M$ and acts as $|H|$ on fixed vectors.

This distinction matters when monodromy includes outer automorphisms.
For example, negation on $\mathbb Z$ gives finite coinvariants and acts
trivially after extending scalars to characteristic two. The integral test
for openness works in every characteristic. The field comparison records
the order condition on the actual subgroup in the reverse implication.
Compare the order condition in §4.11.4 (p. 75).
