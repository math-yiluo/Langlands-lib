# Signed logarithmic basis sums under restriction of roots

`Langlands.Endoscopy.Weighted.basisRestriction` proves all four parts of
[`BasisRestrictionStatement`](BasisRestriction.md). The proof computes with
finite lists and the Euclidean measures used by `LeviSpaces`. Write $M_n(x,z)$
for the ordered sum `moment`, divided by $n!$ as in its definition.

## Counting and signing bases

`BasisRestriction.signedBasis` uses the map
\[
 (s,\sigma)\longmapsto \operatorname{enumerate}(s)\circ\sigma
\]
from `Index U n x` times the permutations of `Fin n`. The range of the tuple
recovers the subset $s$ of indices. Its chosen enumeration is injective, so
the tuple also recovers the permutation. Conversely, an independent tuple of
vectors in $U$ uses distinct indices. Its index map is a bijection onto its
image, and comparison with the chosen enumeration gives the permutation.
Every remaining tuple has zero Gram volume or a weight zeroed by the
restriction to $U$. Reindexing preserves both the volume and the product.
Thus `Fintype.card_perm` gives the multiplicity $n!$ in `ordered_sum`.

For an independent family $v_j$, `gramVolume_transform` applied to the
diagonal matrix with entries $c_j$ multiplies the volume by $\prod_j|c_j|$.
Since $\langle v_j,v_j\rangle>0$,
\[
 |c_j|\operatorname{sign}\langle v_j,c_j v_j\rangle=c_j
\]
even for $c_j=0$. Distributing the logarithmic monomial among these scalars
gives the weights in the ordered sum. When $n=0$ there is one empty ordering,
the Gram determinant and all empty products are one, and $0!=1$.

## Grouping and orthogonal projection

`BasisRestriction.groupMoment` groups tuples $f$ by $g=q\circ f$. Their
volume is then fixed. The choices of $f(j)$ are independent across positions,
so `Finset.prod_univ_sum` turns the sum of products over the fiber into
$\prod_j\sum_{q(i)=g(j)} z_i$. This works for arbitrary $q$.

Put $V_A=\texttt{D.relative}\ A$, $n=\dim V_R-\dim V_L$ and let $p$ be
orthogonal projection onto $V_L^\perp$. In `BasisRestriction.projection`,
`LeviSpaces.d_ne_zero_iff` implies $\dim V_A=n$ for every nonzero coefficient
$d_M^R(L,A)$. The proof can therefore use degree $n$ throughout, take out the
common factorial and interchange the sums over $A$ and tuples.

A dependent tuple remains dependent after projection. For an independent
tuple $v$, `HasFlats` supplies $B\le R$ with $V_B=\operatorname{span}(v)$.
If $d_M^R(L,A)\ne 0$ and $V_A$ contains the tuple, equality of dimensions
forces $V_A=V_B$. The original flat at $A$ is $V_A^\perp\cap\texttt{D.flat}\,\bot$,
so injectivity of `D.flat` gives $A=B$. To evaluate this single term, adjoin
an orthonormal basis $b$ of $V_L$ to $v$. Then
\[
 d_M^R(L,B)\operatorname{vol}(v)
 =\operatorname{vol}(b,v)=\operatorname{vol}(p v).
\]
The first equality uses `gramVolume_sum_eq_measureFactor` with the basis of
the span supplied by $v$. Its dimension hypothesis holds even when addition
is singular. The second uses `gramVolume_join_orthogonalProjection`.

## Restricted characters

`BasisRestriction.restriction` uses $\dim(V_R\cap V_L^\perp)=n$, applies
projection, substitutes $p x_i=y_{q(i)}$ and groups by $q$. It suffices to
compare weights for $y_j\ne 0$, since all tuples containing a zero vector
have zero volume. For these $j$ the vector hypothesis gives
\[
 d_j y_j=\sum_{q(i)=j}p(c_i x_i)=\Big(\sum_{q(i)=j}c_i\Big)y_j.
\]
Cancel $y_j$ and use the given equality of character values on the fiber to
factor out the common logarithm. Every projected vector lies in
$V_R\cap V_L^\perp$, since $V_L\subseteq V_R$ and $x_i\in V_R$. Any $y_j$
outside this intersection therefore has empty fiber, matching the zero
weight in `onFlat`.

## Relation to the source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), `moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
II.3.2, pp. 281–282, gives the signed covolume, logarithm product and empty
basis convention. II.1.7 (9)–(11), pp. 202–203, groups the projected $\rho$
vectors by nonzero restriction. The theorem proves the finite, pointwise
calculation for supplied root data and character evaluations. It assumes
the projected vector identity corresponding to (11). The induction of
orbital classes and the limit in (9) are outside its scope.
