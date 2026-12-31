# One auxiliary split prime for a finite Hecke test

`exists_regularCellRefinement` supplies a single small level $U'$, an auxiliary
prime $q_0$ with a split factor, and an indexed family of ordinary adelic
labels $b$ for a finite set $s$ at a given small level $U$. Each singleton
with coefficient one has regular support at that factor. At every comparison
prime $p\ne q_0$, any given chart splitting at $U$ induces one at $U'$ with
the same local level. If the alternating trace differences vanish on all
these singletons at $U'$, they vanish on every member of $s$ at $U$.

## Choice of factor and level

Work with the ordinary level `inverseOpposite U.obj`. By
[`exists_finiteLocalSupport`](../../HarrisKottwitzHeckeSupport.md), outside a
finite set each label in $s$ has the same local image as some element of
this level. This support calculation is motivated by the factorization of
the finite Hecke test in Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), pp. 661–662.
Choose $q_0$ outside that set by
[`exists_splitGoodPrime_not_mem`](../HarrisTaylorCMKottwitzAuxiliaryPrime.md).
Take an upper place by `nonempty_upperPlace` and use `geometricChartExistence`
with the inverse of `padicAlgClComplexEquiv` at $q_0$.

Write $n=r+1$ using `D.rank_gt_one`. In the coordinates of
`adelicUpperFactorSplit` the first factor is $G=\mathrm{GL}_{r+1}(M)$
at the upper place. Write $H$ for the remaining factors. The product
level formula `map_level_adelicUpperFactorSplit` and the projection lemma
`subgroup_awayProjectionLevel_upperFactor` give $K_0\times R$, with $K_0$
spherical and $R$ compact open in $H$. By
[`exists_regularCellLevel`](RegularCellLevel.md), a small level $U'$ realizes
$I\times R$, with $I$ the subgroup of diagonal reduction. Its splitting
property supplies the required away subgroup at each $p\ne q_0$.

## Labels and descent

Use the local uniformizer $v$ of $M$. Index the family by all pairs
$(d,y)$ of a strictly decreasing integer tuple and an element of $H$.
In product coordinates $b(d,y)=(\operatorname{diag}(v^{d_i}),y)$.
`hasRegularSupportAt_regularCell` proves regularity of the whole refined
double coset for each pair. There is no finiteness assertion about this
family.

For each $g\in s$, the level element with the same local image at $q_0$
has the same first coordinate as $g$ by `adelicUpperFactorSplit_apply`.
Thus this coordinate lies in $K_0$. At $p\ne q_0$ the local inclusion
projects trivially to $G$ by `adelicUpperFactorSplit_localInclusion_fst`.
Apply [`cellAlternatingTrace_descent`](RegularCellTraceDescent.md) using
the second coordinate of $g$ for $y$. The construction of $q_0,U'$ and
$b$ precedes the choice of the comparison prime, test and representations.
