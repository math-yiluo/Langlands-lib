# Simultaneous Haar corrections for standard Levi subgroups

`Langlands.Aubert.General.RationalPointFamily.rationalCellWeights` proves
[`RationalCellWeightsStatement`](RationalCellWeights.md). The argument
uses compact group factorization and the finite relative Weyl group.

Write $M_I,U_I,O_I$ for the literal Levi and the two radicals, with
$O_I$ defined by the standard cocharacter selected in the statement. For
a closed subgroup $A$ and a compact open subgroup $L$ of the ambient
rational point group, put

$$
m_A(L)=\operatorname{vol}_A(A\cap L).
$$

This is `CellWeights.mass` in the proof. All volumes use the default
Borel Haar measures. Write $V(L)$ for the ambient volume and
$D_I(L)=m_{U_I}(L)m_{O_I}(L)$ for the product in `cellVolumeProduct`.
The proof uses real volumes and casts them to $\mathbb C$ in the cell identities.

## Comparing levels for one Levi

Suppose a compact Hausdorff second countable group $H$ factors as $AB$
with $A,B$ closed. Let $F$ be an open subgroup such that $ab\in F$ forces
$a,b\in F$ for $a\in A,b\in B$. Under multiplication, the preimage of
$F$ is $(A\cap F)\times(B\cap F)$. The theorem
`CompactFactorization.exists_pos_eq_smul_map_mul_prod` in
[`CompactFactorizationHaar`](../../../Analysis/Local/CompactFactorizationHaar.md)
expresses Haar measure on $H$ as a constant times the image of product
Haar measure. Evaluating on $H$ and $F$, then using `Subgroup.index_mul_measure`
and cancelling the finite positive measure of $F$, gives `index_product`

$$
[H:F]=[A:A\cap F][B:B\cap F].
$$

Fix $I$, omit the subscript, and write $P=MU$. The dynamic opposite
radical meets $P$ trivially by
`Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic` and the
standard cocharacter comparison. The semidirect projection shows
$M\cap U=1$. For each cell level $K$, the ordered factorization gives

$$
K=(O\cap K)(P\cap K),\qquad P\cap K=(M\cap K)(U\cap K).
$$

Indeed, if $omu\in P$, then $o\in P$ and $o=1$. In each of these
binary products trivial intersection gives uniqueness of the factors.
Thus for a second cell level $L$, membership of a product in $L$ forces
membership of both factors in $L$ by comparison with its factorization
there. Applying `index_product` inside $K$ and then inside $P\cap K$
gives `relIndex_cell`

$$
[K:K\cap L]=[O\cap K:O\cap K\cap L]\,[M\cap K:M\cap K\cap L]\,[U\cap K:U\cap K\cap L].
$$

Neither level
needs to be normal or contained in the other.

`Haar.relIndex_mul_measure` now gives the same ratio
$V/(D_I m_{M_I})$ at $K$ and at $K\cap L$. Reversing the two levels
shows that the ratio at $L$ also has this value. The proof does not
require a cell decomposition of $K\cap L$. The lemma `exists_coefficient`
therefore chooses one nonzero $c_I$ such that for every cell level $L$,

$$
V(L)=c_I D_I(L)m_{M_I}(L).
$$

If there are no such levels, it takes $c_I=1$. In `rational_coefficient`
the rational point group is Hausdorff and second countable by
`rationalPoint_t2Space` and `reductiveRationalPoint_secondCountable`.
Closedness of the parabolic, Levi and radicals supplies the compact
intersections and the required local compactness.

## Normalizing the Levis simultaneously

Fix one compact open subgroup $K_0$ given by
`BruhatTits.rationalPoint_exists_compactOpenSubgroup`. It can be chosen
without imposing any cell condition. For the torus point image $T_0$,
let $W=N(T_0)/Z(T_0)$, finite by `canonicalWeyl_finite`. Choose lifts
$r_w$ and define the positive real number `scale` by

$$
s_I=\sum_{w\in W}m_{M_I}(r_w K_0 r_w^{-1}).
$$

Every summand is positive. Changing a lift multiplies it on the left by
an element of $Z(T_0)$, which lies in every $M_I$ by
`pointCentralizer_le_levi` and `canonicalPointCentralizerComparison`.
Conjugation by this element preserves Levi Haar volume. Here
`standardLevi_modularCharacter_eq_one` uses
`rationalReductiveUnimodularity`, `dynamicCentralizerReductive` and
`standardCocharacter`. Applying `Cohomology.haar_conjugateSubgroup_eq`
inside the Levi proves the independence of lifts in `mass_lift`.

Suppose $n\in N(T_0)$ carries $M_I$ to $M_J$ and $M_I\cap L$ to
$M_J\cap R$. For any compact open $B$, conjugation also carries
$M_I\cap B$ to $M_J\cap nBn^{-1}$. The relative indices of $M_I\cap L$
and $M_I\cap B$ in both orders agree with the corresponding indices
inside $M_J$ by `Subgroup.relIndex_map_map_of_injective`. Expressing
each volume through the intersection of the two traces in its Levi
gives `mass_transport`

$$
m_{M_I}(B)m_{M_J}(R)=m_{M_J}(nBn^{-1})m_{M_I}(L).
$$

Apply this to $B=r_w K_0 r_w^{-1}$ and reindex by $w\mapsto [n]w$.
Independence of lifts identifies the terms on the right. The result is
$s_I m_{M_J}(R)=s_J m_{M_I}(L)$, proved in `scale_balance`.

Finally take $h_I=c_I s_I$ for all $I$. These scalars are nonzero.
Substitution of the two volume formulas into the last identity gives

$$
h_I D_I(L)V(R)=h_J D_J(R)V(L).
$$

This is `HasBalancedCellWeights` for one function on all the labels.
The construction uses no representation classification or conjectural
input about duality.
