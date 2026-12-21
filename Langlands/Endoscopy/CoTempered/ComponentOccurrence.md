# Supercuspidal GL factors on the two components

This is a derived comparison for the exponent applications of Lemma 7.2.3
(p. 125) and Appendix C.1–C.2 (pp. 165–168) of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

For a classical Levi $M\simeq\mathrm{GL}_k(E)\times B$ in $G$,
`ClassicalLevi.Component` assumes the radical lies in a subgroup $H$ and
membership in $H$ on $M$ is membership in $K\le B$ on the second coordinate.
`coords` restricts the coordinate maps in both directions to give a continuous
isomorphism $M\cap H\simeq\mathrm{GL}_k(E)\times K$. `inside` uses the
intersection splitting from `Component.part`. In particular the special case
$K=B$ is allowed. The intersection parabolic need not be maximal.

For $H$ open, `firstEquiv` restricts the normalized Jacquet comparison
`ComponentFunctors.jacquet` to the common GL subgroup. Suppose $M$ is closed
and the Jacquet module on $H$ is admissible of finite length. For a prescribed
irreducible supercuspidal $\rho$ of $\mathrm{GL}_k(E)$, `occurs_iff` gives

$$
 (\exists\sigma,\;\rho\boxtimes\sigma\text{ occurs in }r_P\pi)
 \quad\Longleftrightarrow\quad
 (\exists\tau,\;\rho\boxtimes\tau\text{ occurs in }r_{P\cap H}(\pi|_H)).
$$

Here occurrence requires an irreducible tensor and an actual subquotient.
The comparison quantifies over the residual factors separately. To prove it,
`ascend` first gives finite length and admissibility on the full Levi when
needed. Pullback embeds the subrepresentation order, and the fixed vectors of
an open subgroup inject into those of its preimage. Then `project_first`
restricts a tensor subquotient to GL and takes the subquotient given by the
first factor. Conversely `recover` selects an irreducible subquotient of the
Levi representation contributing that GL factor by exactness of restriction.
It is admissible by the compact open subgroup criterion. After transport to
the product, `cuspidal_embedding_prod` turns the supercuspidal subquotient
into an embedding, and `factor_of_embedding` recovers the tensor. These two
operations and `firstEquiv` give both implications.

`occursTwist_iff` applies `detTwist_cuspidal` before that comparison, retaining
the same determinant twist, real exponent, unitary base, and any predicate on
the base. For an irreducible ambient representation and index two,
`ComponentFunctors.length` gives finite length of the restriction by finite
generation and semisimplicity. `ClassicalLevi.occursTwist_iff_simple` separates
the irreducible subquotients of a finite-length ambient representation using
Jacquet exactness. In the forward direction the simple tensor is smooth as a
subquotient, so one can select a composition factor contributing it. In the
reverse direction exactness for a radical that is a limit of compact subgroups
preserves the ambient subquotient and transitivity finishes. Thus one need
never require the restricted representation to be irreducible.
