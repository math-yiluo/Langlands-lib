# Cocharacter identities for the auxiliary torus

`PreimageLatticeStatement` derives the lattice compatibility used in the
descent of T. Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, Construction 2.7.1, pp. 37–38. That descent compares
two maps into the kernel of the cover of $G$. In the presentation from
Lemma 2.3.2 this requires comparing the cocharacters of the two maximal
tori in the same algebraic fundamental group.

Let $G$ be connected reductive over a field $k$, with separable closure
$K$. Write $X_*$ for cocharacters over $K$. For a homomorphism of
commutative group schemes, `torusLatticeHom` is postcomposition after
base change, as an intertwining map for the Galois actions.

Given the torus $R$ and maps $i:U\to R$, $r:R\to S$, $t:R\to T$
of `GeometricPreimage`, let $d:U\to T$ be the projection from the
simply connected preimage torus. Write $c_T,c_S$ for `latticeProjection`
at $T,S$ respectively. Then

$$X_*(r) X_*(i)=0,\qquad X_*(t) X_*(i)=X_*(d),\qquad
 c_T X_*(t)=c_S X_*(r).$$

The last identity compares maps on all cocharacters of $R$. Its content
is that after geometric conjugation the discrepancy of the two images
lies in the coroot lattice. No choice of a rational conjugator is required.
