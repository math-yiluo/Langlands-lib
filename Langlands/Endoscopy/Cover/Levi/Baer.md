# Disjoint union and the Baer sum of torus covers

`Langlands.Endoscopy.Cover.BaerDecompositionStatement` states the quotient
identity in the last paragraph of T. Kaletha, *On L-embeddings and double
covers of tori over local fields*, Amer. J. Math. 148 (2026), Remark 6.4.6,
pp. 1284–1285. The construction uses §2 p. 1235, Definition 3.1.1 and
Remark 3.1.3 pp. 1236–1238, and the products in §3.2 pp. 1240–1241.
Source `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

The statement uses a locally compact nontrivially normed field $F$, a
finite Galois normed extension $K/F$, a torus $T$, and three `CoverDatum`
on $T$ in these coordinates. `A.IsPartition B D e` says the equivalence
$e:I\sqcup J\simeq R$ intertwines both actions and preserves the labels
on each summand. In the source these are the internal roots of a maximal
torus of a twisted Levi, their complement, and the full roots. Here the
partition is given, the labels may repeat and either or both index sets
may be empty. No geometric construction of the partition or identification
of the complementary cover with a pullback from the abelianization is
asserted.

Write $P=A_\pm\times_{T(F)} B_\pm$ for `A.Pairs B`, with its subgroup
topology. For each datum, `extension` uses exactly `inl` and `projection`
of `DoubleCover`. `SumCover`, `sumQuotient` and `sumExtension` use
`Langlands.GroupTheory.BaerSum`, its quotient map $q$, and the corresponding
extension. The subgroup divided out consists of the pairs
$(i_A(a), i_B(a)^{-1})$ for $a\in\mu_2(\mathbb C)$.

The assertion is existence and uniqueness of a `BaerComparison` satisfying
`Laws`. Its `equiv` is a multiplicative homeomorphism from this Baer sum
with the quotient topology to $D_\pm$, over $T(F)$ and fixing the sign.
`merge` is the composite $m=\mathrm{equiv}\circ q$. For two `FullTuple`
representatives over $t$ with signs $a,b$ and coordinate families $x,y$,
`join` specifies $m$ as the class of the tuple with sign $ab$ and family
$z$ determined by

$$z_{e(\mathrm{inl}\,i)}=x_i,\qquad z_{e(\mathrm{inr}\,j)}=y_j.$$

`products` splits the orbit products for `normSign` and for every
`IsCharacterFamily` on $D$ into the corresponding two products. This
also covers changes of the chosen orbit representatives. The norm product
on vertical tuples controls the quotient relations. `Laws` asserts that
$m$ is an open quotient map, projects to the common rational point, sends
`pairSigns` to $i_D(ab)$, and has kernel equal both to the Baer relation
and to the diagonal copy of $\mu_2$. In particular each individual sign
acts by the same sign in the target.

`IsDoubleCover` is explicit for all three data, so the statement applies
in either characteristic. For a common splitting field in characteristic
zero `Langlands.Endoscopy.Cover.doubleCover` supplies all three inputs.
The general statement only needs the labels over $K$ and these cover
properties. It makes no assertion of their existence in positive
characteristic.
