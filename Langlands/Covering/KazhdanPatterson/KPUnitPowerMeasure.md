# The measure of `n`-th powers of units near `1`

The module `Langlands.Covering.KazhdanPatterson.KPUnitPowerMeasure` works over a
non-archimedean local field \(F\) with an additive Haar measure \(\mu\); no
covering group appears. It computes a series of Haar measures of sets of
\(n\)-th powers of units. The unramified case of the rank-one composite
constant of `KPRootKernelReduction` is evaluated with this series.

The computation is not taken from Kazhdan–Patterson (*Metaplectic forms*,
Publ. Math. IHÉS 59 (1984)). It is elementary: an index comparison between a
subgroup and its preimage under the \(n\)-th power map, and a count of how
close \(x\) is to the \(n\)-th roots of unity.

## Notation

\(|\cdot|\) is `LocalField.residueNormalizedAbsoluteValue F`, written `‖x‖ₐ` in
the Lean file, and \(q\) is `LocalField.residueCardinality F`. Write
\(\mathcal O=\{|x|\le1\}\), \(\mathcal O^\times=\{|x|=1\}\),
\(W=\{y^n : |y|=1\}\) and, for \(k\ge1\),
\(P_k=\{x : |x^n-1|\le q^{-k}\}\).

## Discreteness of the absolute value

- `one_lt_residueCard`, `residueCard_pos`, `residueCard_inv_pos`,
  `residueCard_inv_lt_one`: \(1<q\), so \(0<q^{-1}<1\).
- `residueAbs_uniformizer`: \(|\varpi|=q^{-1}\) for the uniformizer
  `LocalField.uniformizer F`.
- `exists_residueAbs_eq_zpow`, `exists_residueAbs_eq_inv_pow`: a nonzero
  \(x\) has \(|x|=q^k\) with \(k\in\mathbb Z\), and \(|x|=q^{-m}\) with
  \(m\in\mathbb N\) when \(|x|\le1\).
- `residueAbs_le_inv_of_lt_one`: \(|x|<1\) implies \(|x|\le q^{-1}\).
- `residueAbs_eq_one_of_inv_lt_of_lt`: \(q^{-1}<|x|<q\) implies \(|x|=1\).
- `residueAbs_eq_one_of_pow_eq_one`: \(n\)-th roots of unity have absolute
  value \(1\) (for \(n\ne0\)).

## Subgroups of units

- `kpAbsOneUnits F`: the subgroup of \(F^\times\) of units with \(|y|=1\).
- `kpPrincipalUnits F k`: the subgroup of units with \(|y|=1\) and
  \(|y-1|\le q^{-k}\).
- `kpUnitPowers F n`: the image of `kpAbsOneUnits F` under \(y\mapsto y^n\).
- `kpUnitPowerSet F n`: the set \(W\subseteq F\) of \(y^n\) with \(y\in F^\times\),
  \(|y|=1\).

The `image_*` lemmas identify the images of these subgroups in \(F\):
`image_kpAbsOneUnits` (\(\mathcal O^\times\)), `image_kpPrincipalUnits`,
`image_kpUnitPowers` (\(W\)), `image_inf` (images of intersections),
`image_kpPrincipalUnits_inf_kpUnitPowers` (\(W\cap\{|u-1|\le q^{-k}\}\)) and
`image_comap_kpPrincipalUnits_inf` (for \(n,k\ne0\), the preimage of
`kpPrincipalUnits F k` in `kpAbsOneUnits F` under the \(n\)-th power map
is \(P_k\)). `residueAbs_of_mem_kpUnitPowerSet` gives \(|u|=1\) on \(W\).

`relIndex_kpPrincipalUnits_inf_kpUnitPowers`: the index of
\(W\cap\{|u-1|\le q^{-k}\}\) in \(W\) equals the index of \(P_k\) in
\(\mathcal O^\times\), as relative indices of subgroups of \(F^\times\). This
is `Subgroup.relIndex_comap` for the surjection
\(\mathcal O^\times\to W\), \(y\mapsto y^n\).

## Closed sets

`kpUnitPowerSet_eq_image` writes \(W\) as the image of \(\mathcal O^\times\)
under \(x\mapsto x^n\). Since \(\mathcal O^\times\) is compact
(`isCompact_residueAbsSphere`), \(W\) is closed (`isClosed_kpUnitPowerSet`).
`isClosed_residueAbs_comp_le` gives the closedness of \(\{|f(x)|\le R\}\) for
continuous \(f\), and `kpUnitPowers_le_kpAbsOneUnits` the inclusion
\(W\subseteq\mathcal O^\times\) on the level of subgroups.

## Haar measure: scaling, balls and indices

- `measure_preimage_mul_left`: for \(d\ne0\) and measurable \(A\),
  \(\mu(d^{-1}A)=|d|^{-1}\mu(A)\), where \(d^{-1}A\) is written as the preimage
  of \(A\) under \(x\mapsto dx\).
- `measure_residueAbs_sub_le`:
  \(\mu\{|x-a|\le q^{-k}\}=q^{-k}\mu(\mathcal O)\).
- `measure_residueAbsBall_ne_top`, `measurableSet_residueAbsSphere`,
  `measure_residueAbsSphere_ne_top`, `measure_residueAbsBall_one_ne_zero`.
- `measureReal_residueAbs_eq_one`:
  \(\mu(\mathcal O^\times)=(1-q^{-1})\mu(\mathcal O)\).
- `relIndex_ne_zero_of_measure` and `measure_eq_relIndex_mul`: let
  \(H\le G\) be subgroups of \(F^\times\) whose elements have absolute value
  \(1\), with the image of \(H\) in \(F\) measurable. If that image has
  positive measure and the image of \(G\) has finite measure, then
  \([G:H]\) is finite. When \([G:H]\) is finite,
  \(\mu(G)=[G:H]\,\mu(H)\) for the images in \(F\). The proof decomposes \(G\)
  into the cosets of \(H\). Multiplication by a unit of absolute value \(1\)
  preserves \(\mu\), so every coset has measure \(\mu(H)\).
- `measure_residueAbs_pow_sub_one_le_ne_zero`: for \(k\ge1\), \(P_k\) contains
  the ball \(\{|x-1|\le q^{-k}\}\) and so has positive measure.
- `measure_kpUnitPowerSet_inter_mul`: for \(n,k\ge1\),
  \[
  \mu\bigl(W\cap\{|u-1|\le q^{-k}\}\bigr)\,\mu(\mathcal O^\times)
    =\mu(W)\,\mu(P_k).
  \]
  Both sides are \(I\,\mu(W\cap\{|u-1|\le q^{-k}\})\,\mu(P_k)\), where \(I\) is
  the common index of the previous section. \(I\) is finite because \(P_k\) has
  positive measure.

## Counting the depth of \(x^n-1\)

`kpDepthCount F a` is \(\sum_{i\ge0}\mathbf 1[a\le q^{-(i+1)}]\) in
\([0,\infty]\). It equals \(m\) at \(a=q^{-m}\) (`kpDepthCount_inv_pow`),
\(\infty\) at \(a=0\) (`kpDepthCount_zero`) and \(0\) for \(a>q^{-1}\)
(`kpDepthCount_of_inv_lt`). `kpDepthCount_eq_tsum_indicator` writes
\(x\mapsto\) `kpDepthCount F |f x|` as a series of indicator functions.

`kpDepthCount_pow_sub_one`: if \(F\) contains a primitive \(n\)-th root of
unity, \(n\ge1\), then for every \(x\in F\)
\[
\operatorname{depth}|x^n-1|=\sum_{z^n=1}\operatorname{depth}|x-z|,
\]
the sum running over `Polynomial.nthRootsFinset n 1`. The proof uses
\(x^n-1=\prod_z(x-z)\) (`Polynomial.X_pow_sub_one_eq_prod`). If \(x^n=1\),
both sides are infinite. If \(|x|>1\), both sides vanish. Otherwise every
\(|x-z|\) is \(q^{-m_z}\) and \(|x^n-1|=q^{-\sum_z m_z}\).

## The series of measures

- `measurable_kpDepthCount_comp`, `lintegral_kpDepthCount_comp`: for
  continuous \(f\),
  \(\int\operatorname{depth}|f(x)|\,d\mu=\sum_{i\ge0}\mu\{|f(x)|\le q^{-(i+1)}\}\).
- `hasSum_residueCard_inv_pow_succ`: \(\sum_{i\ge0}q^{-(i+1)}=1/(q-1)\).
- `lintegral_kpDepthCount_residueAbs_sub`:
  \(\int\operatorname{depth}|x-a|\,d\mu=\mu(\mathcal O)/(q-1)\).
- `tsum_measure_residueAbs_pow_sub_one_le` (in \([0,\infty]\)) and
  `hasSum_measureReal_residueAbs_pow_sub_one_le` (in \(\mathbb R\)): with a
  primitive \(n\)-th root of unity in \(F\) and \(n\ge1\),
  \[
  \sum_{i\ge0}\mu(P_{i+1})=\frac{n\,\mu(\mathcal O)}{q-1}.
  \]
  This integrates the identity of `kpDepthCount_pow_sub_one`. The \(n\) roots
  of unity contribute \(\mu(\mathcal O)/(q-1)\) each.
- `hasSum_measureReal_kpUnitPowerSet_inter`: under the same hypotheses,
  \[
  \sum_{i\ge0}\mu\bigl(W\cap\{|u-1|\le q^{-(i+1)}\}\bigr)
    =\frac{n\,q\,\mu(W)}{(q-1)^2}.
  \]
  By `measure_kpUnitPowerSet_inter_mul` the \(i\)-th term is
  \(\mu(W)\mu(P_{i+1})/\mu(\mathcal O^\times)\). The value follows from the
  previous series and \(\mu(\mathcal O^\times)=(1-q^{-1})\mu(\mathcal O)\).
- `measureReal_kpUnitPowerSet_pos`: if \(n\ne0\) in \(F\), then
  \(\mu(W)>0\). By Hensel's lemma (`exists_pow_eq_of_valuation_sub_one_le` in
  `KPSimpleCongruence`), \(W\) contains a neighbourhood of \(1\).
