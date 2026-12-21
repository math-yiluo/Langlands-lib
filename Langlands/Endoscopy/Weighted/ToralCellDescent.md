# Descent at a regular toral element of a Levi

This is a local ingredient for the Levi terms in Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §16.1 and (16.2.2) in Lemma 16.14.
The formulation for two arbitrary families of vertices is an internal
specialization of `leviDescent` using `parahoricRadical`.

Let $M$ be an integral model of $G$ over the ring of integers of a
nonarchimedean local field $F$. An integral cocharacter determines a
Levi $L$, an inclusion $i$ and a unipotent radical $U$ on the generic
fibre. For $x$ in the Lie algebra of $L$, `RationalLie.ToralCell` requires
connected reductive generic and special fibres and a maximal torus
representing the full scheme centralizer of $di(x)$ in $G$.

`ToralCell.integral` compares two systems of vertices on the left
stabilizer quotients. Their dimensions and indexing sets may differ.
If the ambient weight at $i(l)uk$ equals the Levi weight at $l$ for
all $l\in L(F)$, $u\in U(F)$ and $k\in K=M(\mathcal O_F)$, then
the discriminant-normalized weighted orbital integrals agree for
the ambient Lie lattice and its inverse image by $di$. The Haar measures
give $K$ and $i^{-1}K$ mass one, the Levi stabilizer measure pushes
forward to the ambient stabilizer measure, and both quotient measures
satisfy the corresponding integration formulas.

The proof identifies $di(x)$ as a vector of weight zero. The cocharacter
therefore factors through the representing torus. Commutativity puts the
torus inside the Levi, and injectivity of $di$ gives `stabilizer_eq`.
The Levi bracket preserves the positive and negative weight spaces, so
`RadicalOpposition.centralizer_det` gives the nonvanishing discriminant.
The integral decomposition in `leviLatticeActual` gives `split` by
applying `leviLattice` to the additive subgroup of integral vectors.

The factor identity implies local constancy of both scalar weights by
right invariance under the two open subgroups. The same invariance of the
unit tests gives measurability of the orbit functions. The two reductivity
hypotheses imply smoothness of the integral model. Now `leviIwasawa`
computes the quotient integral and `parahoricRadical` changes variables
on $U(F)$ at every Levi conjugate of $x$. The Jacobian is the ratio of
the two discriminant factors. With the integral radical and its Lie
lattice of mass one, these facts supply the inputs of `leviDescent` in
arbitrary characteristic. `CellRow.Comparison.term_toral` applies the
result to the vertices extended along the Iwasawa decomposition.
