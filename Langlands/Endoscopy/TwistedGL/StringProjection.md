# The standard projection for the two orders of the strings

`StringProjectionStatement` gives the p-adic GL projection in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §3.3,
pp. 66–69, including Lemma 3.3.1 on p. 69. The input is on the
representation side of local Langlands. Each summand comes with its
discrete-series representation \(\tau_{ij}\). The statement does not
construct or assert a parameter correspondence.

## The inducing data

Fix positive total rank, a general linear Levi with block shape \(B\),
and centered strings \(A\) on its factors. The normalization uses a
unitary additive character of the p-adic field and a self-dual Haar
measure. At each weight of each row, take the normalized product of
the contributing discrete series. The statement asserts these products
are irreducible admissible tempered representations. In `A.first` order
their parameters \(s_k\) equal `A.exponent k` divided by two. They
decrease strictly in each row. In the order read by `A.secondOrder`,
the real parts are weakly decreasing over the entire list.

Write \(I_1\) and \(I_2\) for the corresponding normalized inductions
with their twists, and \(I_1^{\mathrm{rev}}\) for the induction after
reversal within each row. There exist regular normalized presentations
of all the row reversals and a unique normalized reordering value
\(R_2:I_2\to I_1\), with the target identification of `ReorderingValue`.
A family of Speh factors exists. For every such family let \(\pi_i\)
be its product on Levi block \(i\), as in `UnitaryStringRows`.

## The two maps

`RealizesStandardModule` expresses the following conclusions for every
regular choice of the row presentations. Let \(L_i\) be the image of the
reversal on row \(i\) and \(I_P(L)\) the induction of these images, with
zero outer shift. The maps of `StandardQuotient` give
\[
 I_1 \xrightarrow{\ q\ } I_P(L)
     \xrightarrow{\ j\ } I_1^{\mathrm{rev}}.
\]
Here \(q\) is onto, \(j\) is injective and \(jq\) is the normalized
operator for the block diagonal reversal `A.reversal`. The \(L_i\) are
unitarizable irreducible quotients of their rows, isomorphic to
\(\pi_i\), and \(I_P(L)\) is isomorphic to the normalized product of
the \(\pi_i\).

Finally `langlandsProjection` is the actual composition
\[
 I_2 \xrightarrow{\ R_2\ } I_1 \xrightarrow{\ q\ } I_P(L).
\]
It is nonzero and surjective, and its target is the irreducible head of
\(I_2\). The additional scalar assertion in `IsStandardProjection` says
every intertwiner between these source and target representations is a
scalar multiple of \(qR_2\). This is the form of uniqueness used for
descent of operators to the quotient.
