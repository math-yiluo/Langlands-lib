# Diagonal reduction at one upper factor of the Harris CM tower

Fix a split rational prime \(q\), an unramified chart `cq`, a choice of
splitting `hq` and an upper place \(w\). Write \(L\) for the field of
`splitPlaceField w.1`, \(G=\mathrm{GL}_{r+1}(L)\) and
\(e=\) `adelicUpperFactorSplit cq hq w`. This identifies the finite adelic
group with \(G\times Y\), where \(Y\) comprises the other upper factors,
the multiplier and the group away from \(q\).

## The refined level

For a small level \(U\), its ordinary subgroup \(K_U\) is
`(inverseOpposite U.obj).subgroup`. The change from ordinary points to
right frames is \(g\mapsto\operatorname{op}(g^{-1})\), as in
[`inverseOppositeContinuousEquiv`](../../HarrisTaylorCMCoefficientReduction.md).
Suppose \(e(K_U)=K_0\times R\), where \(K_0=\mathrm{GL}_{r+1}(\mathcal O_L)\)
is the underlying subgroup of `sphericalOpenSubgroup`. The result
`CountChart.exists_regularCellLevel` gives one small level \(U'\) with
\[
 e(K_{U'})= I\times R,\qquad
 I=(\text{integral diagonal subgroup})\, K(1),
\]
where \(K(1)\) is the first principal congruence subgroup. Thus reduction
of the whole matrix is diagonal. Both the strictly upper and strictly lower
entries vanish in the residue field.

The definition `CountChart.regularCellOrdinaryLevel D cq hq w U` forms
\(V=e^{-1}(I\times\operatorname{pr}_Y(e(K_U)))\) as a compact open
level for any \(U\). Under the product hypothesis,
`subgroup_awayProjectionLevel_upperFactor` from
[the upper factor splitting](../HarrisTaylorCMKottwitzRegularLevel.md)
identifies \(R\) as a compact open subgroup, even though the hypothesis names
only a subgroup. For singleton blocks the [Levi congruence subgroup](../../../../Group/GL/LeviCongruenceSubgroup.md)
is compact open by `isCompact_leviCongruenceOpenSubgroup`. The inclusion
`leviCongruenceSubgroup_le_integral` and `principalLevelSubgroup_zero`
give \(I\le K_0\). Transporting the product by \(e^{-1}\) gives a level
\(V\) with membership criterion
\[
 g\in V\quad\Longleftrightarrow\quad g\in K_U\ \text{and}\ e(g)_1\in I.
\]
After transport to the opposite group this inclusion gives smallness by
monotonicity. Applying `inverseOpposite` recovers \(V\) exactly.

## Preserving the chart at the comparison prime

For every prime \(p\ne q\) and every chart splitting \(K_U\) at \(p\),
the same chart splits \(K_{U'}\). More precisely, if the local factor
is the given chart level \(P\) pulled back by `dividingLocalMap`, then the
new away factor is the inverse image of \(K_{U'}\) under `awayInclusion`.
The sole excluded prime \(q\) is independent of the comparison chart,
weight, power, coefficient place and test coefficients.

* `KottwitzLocal.adelicUpperFactorSplit_localInclusion_fst` uses
  `finiteLocalMap_localInclusion_of_not_mem` at the rational place of \(q\).
  Consequently \(e(\operatorname{localInclusion}_p(x))_1=1\) for every
  local point \(x\). For \(x\in P\), `localInclusion_mem` and the membership
  criterion above therefore put the inclusion of \(x\) in \(V\).
* `KottwitzUnramified.map_finiteAdelicPointsSplit_of_localInclusion_mem`
  works for any subgroup of a split level containing the local inclusions
  of \(P\). By [the local and away inclusion identities](../HarrisTaylorCMKottwitzHeckeTraceReduction.md),
  each adelic point is the product of its two inclusions. For a point in
  the subgroup, `localSplit_fst_mem` places the first coordinate in \(P\).
  Cancelling its inclusion leaves the away inclusion in the subgroup.
  The converse follows by multiplication.

## Regularity of the entire double coset

Let `FML.ord` of \(v\in L^\times\) be one, let \(d\) be a strictly decreasing
integer weight, and take any \(y\in Y\). With
\(t_d=\operatorname{diag}(v^{d_i})\), the singleton presentation with label
\(g=e^{-1}(t_d,y)\) satisfies
[`HasRegularSupportAt`](../HarrisTaylorCMKottwitzRegularSupport.md) at
`w.1` for arbitrary coefficients. `CountChart.hasRegularSupportAt_regularCell`
uses only the refined product equality. For every \(k_1,k_2\in K_{U'}\),
`adelicUpperFactorSplit_apply` and `baseCoordinatesMulEquiv_fst_val` identify
the matrix in `IsRegularAtPlace` with the matrix of \(e(k_1 g k_2)_1\).
It belongs to \(I t_d I\) by the product equality. The label uses the
ordinary diagonal itself, with no inversion, index or volume factor.

The valuation convention matters. `isUniformizingElement_of_ord_eq_one`
gives multiplicative valuation less than one, so
[`kpCell_strict`](../../../../Covering/KazhdanPatterson/KPCellLattice.md)
gives strictly increasing multiplicative valuations on the diagonal.
[`kpRegularCell_regular`](../../../../Covering/KazhdanPatterson/KPRegularCell.md)
then gives `JacquetLanglands.IsRegularSemisimple`, precisely separability
of the characteristic polynomial. This uses the linear group and imposes
no restriction on the residue characteristic or the away coordinate.

These are deductions from the indicated Library results. The transitive
axioms of each of the four theorems are `propext`, `Classical.choice` and
`Quot.sound`.
