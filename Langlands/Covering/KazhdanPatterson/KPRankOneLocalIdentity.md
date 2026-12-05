# Measures of the power-congruence sets

The rank-one constant of the composite of two intertwiners contains the
sum \(\sum_{i\ge1}\int_{K_i}G_\chi\). Here \(K_i\) is the set of \(n\)-th
powers in \(1+\varpi^i\mathcal O\) (`kpPowerUnitSet`), and \(G_\chi\) the
weight `kpPowerClassWeight` of the module
`Langlands.Covering.KazhdanPatterson.KPRankOneTateIntegrals`. This module
evaluates the sum for every \(n\) with \(n\ne0\) in \(F\) and every
continuous \(\chi\) trivial on the \(n\)-th roots of unity. The residue
characteristic may divide \(n\). The main result is
`one_sub_mul_tsum_integral_kpPowerUnitSet`:
\[
(1-|\varpi|)\sum_{i\ge1}\int_{K_i}G_\chi
 =|n|\,|\varpi|^{\max(f,1)}\,\mu(\mathcal O),
\]
where \(f\) is the conductor of \(\chi\)
(`LocalFieldData.multiplicativeConductor` of the ambient local-field
data). The hypothesis is that \(F\) contains a primitive \(n\)-th root of
unity.

In Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), the
rank-one constant is obtained by a local computation when \(|n|=1\), and by
global methods otherwise (printed pp. 70–71, PDF pp. 37–38). The proof
here is local throughout. It has two steps:

1. An index argument: \(\mu(K_i)\,n=|n|\,\mu(B_i)\), where \(B_i\) is the
   set of \(n\)-th roots of \(K_i\).
2. A local identity: the character sums over the sets \(B_i\) are \(n\)
   times those over the principal units. It comes from
   \(y^n-1=\prod_\zeta(y-\zeta)\).

## Sets and subgroups

- `kpCongruenceSet ϖ ζ i` is \(\zeta+\varpi^i\mathcal O\), and
  `kpRootCongruenceSet ϖ n i` is \(B_i=\{y:y^n\in1+\varpi^i\mathcal O\}\).
  They are measurable (`measurableSet_kpCongruenceSet`,
  `measurableSet_kpRootCongruenceSet`, and `measurableSet_kpPowerUnitSet`
  for \(K_i\)). For \(i\ge1\) their elements are units
  (`valuation_eq_one_of_sub_one_le`,
  `valuation_eq_one_of_mem_kpCongruenceSet`,
  `valuation_eq_one_of_mem_kpRootCongruenceSet`).
- `mem_principalUnits_ofInstances_iff`: the principal-unit filtration
  `LocalFieldData.principalUnits` of the ambient data, in terms of the
  valuation and a uniformizing element. Its proof uses
  `AllField.RankinSelberg.discreteValuation_of_isUniformizingElement`.
- `kpRootLevelSubgroup n i`: the preimage of the principal units of level
  \(i\) under the \(n\)-th power map. For \(i\ge1\) its elements are the
  units in \(B_i\) (`mem_kpRootLevelSubgroup_iff`). It contains the
  \(n\)-th roots of unity (`mem_kpRootLevelSubgroup_of_pow_eq_one`). It is
  open (`isOpen_kpRootLevelSubgroup`). It has finite index in
  \(\mathcal O^\times\), since \(\mathcal O^\times\) is compact
  (`finite_quotient_kpRootLevelSubgroup`).

## The index argument

- `measure_preimage_mul_left_of_valuation_eq_one` and
  `measureReal_biUnion_translates`: multiplication by a unit preserves the
  Haar measure, so \(N\) pairwise disjoint unit translates of a set have
  \(N\) times its measure.
- `measureReal_valuation_eq_one`:
  \(\mu(\mathcal O^\times)=(1-|\varpi|)\mu(\mathcal O)\).
- `pow_mem_kpPowerUnitSet_iff` and `exists_pow_eq_of_mem_kpPowerUnitSet`:
  \(K_i\) is the set of \(n\)-th powers of the root-level subgroup.
- `measureReal_kpPowerUnitSet_mul`: for \(i\ge1\), if \(F\) has \(n\)
  distinct \(n\)-th roots of unity, then
  \(\mu(K_i)\,n=|n|\,\mu(B_i)\).

  Proof. Let \(t_1,\dots,t_N\) represent the cosets of the root-level
  subgroup \(B\) in \(\mathcal O^\times\). Then \(\mathcal O^\times\) is
  the disjoint union of the translates \(t_jB_i\), and
  \(\mathcal O^{\times n}\) is the disjoint union of the translates
  \(t_j^nK_i\). Disjointness in the second case uses that \(B\) contains
  the \(n\)-th roots of unity: if \(t_j^nb^n=t_k^nb'^n\), then
  \(t_j^{-1}t_k\in\mu_nB=B\). So \(\mu(\mathcal O^\times)=N\mu(B_i)\) and
  \(\mu(\mathcal O^{\times n})=N\mu(K_i)\). The mass
  \(\mu(\mathcal O^{\times n})=(1-|\varpi|)\mu(\mathcal O)|n|/n\) is
  `measureReal_unitPowerSet` (module
  `Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit`). It rests on
  the index \([F^\times:F^{\times n}]\) of `kpLocalUnitPowerIndex`.

## Character integrals

`kpInverseCharacterFunction χ` is \(y\mapsto\chi(y)^{-1}\) on
\(F^\times\), extended by \(0\) (`kpInverseCharacterFunction_unit`). It
is multiplicative (`kpInverseCharacterFunction_mul`) and continuous at
every nonzero point (`continuousAt_kpInverseCharacterFunction`).

- `integral_indicator_kpInverseCharacterFunction`: orthogonality on a
  subgroup of units.
- `integral_indicator_kpRootCongruenceSet` and
  `integral_indicator_kpCongruenceSet_one`: the cases \(B_i\) and
  \(1+\varpi^j\mathcal O\), \(i,j\ge1\). The integral is the measure if
  \(\chi\) is trivial on the subgroup, and \(0\) otherwise.

## The local identity

- `kpOrder`, `kpOrder_unit`, `kpOrder_mul`, `kpOrder_prod`,
  `valuation_le_pow_iff_kpOrder`:
  the order of an element of \(F\) and its additivity.
- `sum_range_ite_le`, `tsum_ite_le`, `tsum_sum_ite_le`: counting the
  levels below an order.
- `tsum_indicator_kpRootCongruenceSet_eq`: the identity pointwise. Let
  \(\zeta_0\) be a primitive \(n\)-th root of unity and \(y^n\ne1\). The
  number of \(i\ge1\) with \(y\in B_i\) is the total number of pairs
  \((\zeta,j)\), \(\zeta^n=1\), \(j\ge1\), with
  \(y\in\zeta+\varpi^j\mathcal O\). For a unit \(y\) this is
  \(\operatorname{ord}(y^n-1)=\sum_\zeta\operatorname{ord}(y-\zeta)\),
  from \(y^n-1=\prod_\zeta(y-\zeta)\) (`Polynomial.X_pow_sub_one_eq_prod`).
  For a non-unit both counts are \(0\).
- `isOpen_uniformizerBall`, `setOf_valuation_eq_one_eq_residueShell`,
  `isCompact_setOf_valuation_eq_one`,
  `exists_bound_kpInverseCharacterFunction`,
  `integrable_indicator_kpInverseCharacterFunction`,
  `integral_norm_indicator_le`: the inverse character is bounded and
  integrable on the compact set of units.
- `measureReal_kpCongruenceSet`, `measure_kpCongruenceSet_ne_top`:
  \(\mu(\zeta+\varpi^j\mathcal O)=|\varpi|^j\mu(\mathcal O)\).
- `integral_indicator_kpCongruenceSet_root`: translating by a root of unity
  \(\zeta\), on which \(\chi\) is trivial, gives
  \(\int_{\zeta+\varpi^j\mathcal O}\chi^{-1}=
  \int_{1+\varpi^j\mathcal O}\chi^{-1}\).
- `measureReal_kpRootCongruenceSet_le`: by the index argument,
  \(\mu(B_i)\le(n/|n|)|\varpi|^i\mu(\mathcal O)\), which is summable.
- `tsum_integral_kpRootCongruenceSet`: the local identity
  \[
  \sum_{i\ge1}\int_{B_i}\chi^{-1}=n\sum_{j\ge1}\int_{1+\varpi^j\mathcal O}\chi^{-1}.
  \]
  Integrate the pointwise identity against \(\chi^{-1}\); the roots of
  unity form a null set. Exchange sums and integrals; the bounds above
  make the sums of integrals of norms summable. Then use the translation
  invariance over the \(n\) roots of unity.

## Assembly

- `one_sub_mul_tsum_ite_pow`: \((1-r)\sum_{j\ge0,\ f\le j+1}r^{j+1}m=
  r^{\max(f,1)}m\) for \(0\le r<1\).
- `forall_kpPowerClassWeight_eq_one_iff`: \(G_\chi\equiv1\) on \(K_i\)
  exactly when \(\chi\) is trivial on the root-level subgroup, since
  \(G_\chi(b^n)=\chi(b)^{-1}\) for units \(b\).
- `integral_indicator_kpPowerUnitSet_eq`:
  \(\int_{K_i}G_\chi=(|n|/n)\int_{B_i}\chi^{-1}\).
- `tsum_integral_kpPowerUnitSet`:
  \(\sum_{i\ge1}\int_{K_i}G_\chi=|n|\sum_{j\ge1}\int_{1+\varpi^j\mathcal O}\chi^{-1}\).
- `one_sub_mul_tsum_integral_kpCongruenceSet`:
  \((1-|\varpi|)\sum_{j\ge1}\int_{1+\varpi^j\mathcal O}\chi^{-1}=
  |\varpi|^{\max(f,1)}\mu(\mathcal O)\). The integral over level \(j\) is
  \(|\varpi|^j\mu(\mathcal O)\) exactly when \(f\le j\)
  (`LocalFieldData.multiplicativeTrivialAt_iff_conductor_le`), and \(0\)
  otherwise.
- `one_sub_mul_tsum_integral_kpPowerUnitSet`: the main result above.
