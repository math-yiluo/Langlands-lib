# Lemma 5.4 when the Levi has all the roots

This module proves `Facet.FullParabolicStatement` of
`FacetInheritedParabolicReduction`: the case of Waldspurger, *Endoscopie et
changement de caractéristique, intégrales orbitales pondérées*, Ann. Inst.
Fourier 59 (2009), Lemma 5.4 (pp. 1791–1792), in which the parabolic is the
whole group. The theorem is `Facet.fullParabolic`.

Notation is as in `FacetInheritedParabolic`. Let `J : Y.Parabolic R q` be an
inherited parabolic chart \(Q=LU\) whose Levi chart `J.L` has all the roots
\(R\) of the ambient chart, with Levi inclusion \(l\) = `J.l`, let
`U : Y.At Z` be a compact open with group \(K_v\) = `U.compact.K`, and let
\(n\) lie in the integral points of the base model. For \(f\) the inflation
of \(\varphi\), the theorem `Inherited.Parabolic.integral_eq` proves

\[
 I_{Q,n}=\operatorname{vol}(K_v)\,\chi(0)\,J_M^G(z,f),
\]

that is, `J.integral z hL mL du U n χ φ = U.volume * χ 0 * U.value z hz m φ`,
for every regular \(z\), every orbit measure `m` of the ambient stabilizer
and `mL` of the stabilizer in \(L\), and every Haar measure `du` on the
radical. In Lemma 5.4 this is the case \(Q=G\), with
\(\varphi_G=\operatorname{vol}(K_v)\chi(0)\varphi\) and no lower terms. In the
data of `Inherited.Parabolic` the Levi \(L\) is a separate group with its own
model and orbit measure, so the proof first identifies \(L\) with the
ambient group along \(l\).

## The Levi is the whole group

- `surjective_lie`: the rational Lie map of \(l\) is onto. Over the
  separable closure the Lie algebra of the ambient group is spanned by the
  torus and the root spaces of \(R\) (`Y.C.expand` is onto), and all of these
  lie in the image of the Lie algebra of \(L\) (`J.restricts.expand` with
  `insertRoots_refl`). The image of \(l\) is a closed subgroup represented by
  \(l\), so its Lie algebra is that image (`SubgroupFunctor.lie_eq_range`,
  `SubgroupFunctor.lie_eq_map_baseChange`), and an \(F\)-vector whose scalar
  extension lies in it lies in the rational image
  (`Lie.AdBaseChange.mem_of_one_tmul_mem_baseChange`).
- `isIso_l`: since the ambient group is connected,
  `Lie.isIso_of_surjective_targetMapLinear` turns the closed immersion \(l\)
  with surjective Lie map into an isomorphism.
- `range_Q`, `isIso_Q`: \(l\) factors through the parabolic inclusion
  \(p\) (`J.Q.inclusion`), so \(p\) has full range and is an isomorphism
  (`isIso_of_full_range`).
- `unipotent_eq_one`, `unipotent_injective`, `subsingleton_U`: composed with
  the isomorphism \(p\), the radical of \(Q\) is a unipotent radical of the
  reductive ambient group (`IsUnipotentRadical.comp_iso`), so its range is
  trivial (`hasTrivialUnipotentRadical`). The radical maps injectively into
  the ambient group on rational points, so it has a single rational point.

## The integrand

- `radicalMass_eq`, `radical_real_ne_zero`: the radical mass is the total
  mass of `du`, which is finite and nonzero on the one-point group.
- `height_eq_zero`, `heightVector_eq_zero`: for \(g\) in the common norm
  kernel, `LocalParabolic.height_eq` with the point \(p^{-1}(g)\) and
  `valuationHeight_map` along \(p^{-1}\) followed by the retraction show that
  the height of \(Q\) at \(g\) vanishes
  (`FixerTopology.valuationHeight_eq_zero_iff`). The common norm kernel
  contains every compact subgroup
  (`Plancherel.compactSubgroup_le_rationalCommonNormKernel`).
  It therefore contains \(n\) from the special compact at \(v_0\) and
  \(x\) from \(K_v\). Closure under multiplication puts \(nx\) in the
  kernel as well.
- `test_mk`: the test at the class of \(a\in L(F)\) is the ambient orbit
  function at the class of \(l(a)g\) (`GeometricLie.target_smul`,
  `map_point`).
- `surjective_chambers`, `weight_mk_vertices`: every ambient parabolic of
  `Y.parabolics` lies in \(Q=G\), so the chambers of `J` are all of them and
  the weight at the class of \(a\) is the Arthur weight of the ambient
  vertices at the class of \(l(a)g\).

## The measures

- `pointEquiv`: \(l\) on rational points as an isomorphism of topological
  groups (`rationalPoints.mapEquiv`, `continuous_rationalPoints_map`).
- `map_groupHaar`: it carries the model Haar measure of \(L\) to that of the
  ambient group, since the integral points of the model of \(L\) are the
  preimage of those of the base model (`J.compact`) and both measures are
  normalized on them (`Measure.haarMeasure_eq_iff`).
- `stabilizerEquiv`, `quotientEquiv`: it restricts to the stabilizers
  (`mem_centralizer_iff`) and induces a homeomorphism of the orbit
  quotients.
- `map_quotientMeasure`: the image of the stabilizer measure of `mL` is that
  of `m`, since both give mass one to the largest compact subgroup
  (`measurePreserving_of_largestCompact`). By `isCompatible_map_equiv` the
  image of the quotient measure of `mL` is compatible with the ambient model
  Haar measure and the stabilizer measure of `m`, so it is the quotient
  measure of `m` (`IsCompatible.unique`, with the stabilizer closed by
  `RationalLie.stabilizerStatement`).
- `inner_eq`: for each \(g\), the integral over the quotient for \(L\) of
  test times weight is the integral over the ambient quotient of the Arthur
  integrand at the right translate by \(g\), and right invariance of the
  ambient quotient measure removes the translation. The result is the
  `arthurIntegral` of the ambient vertices and orbit function.

## Assembly

In `integral_eq`, the integrand over the radical does not depend on the
radical point and equals \(\chi(0)\) times the integrand of `inner_eq` at
\(nx\). The integral over the radical gives the total mass of `du`, which
cancels the radical mass; `inner_eq` makes the integrand over \(K_v\)
constant, and its integral gives `U.volume`. Unfolding `At.value`,
`Chart.integral` and `weightedLieIntegral` exhibits the same discriminant
factor on both sides. `fullParabolic` takes the empty family of
corrections, for which the sum in `Parabolic.Expands` vanishes.
