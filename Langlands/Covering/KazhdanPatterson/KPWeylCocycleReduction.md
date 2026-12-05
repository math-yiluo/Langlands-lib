# Reduction of the Weyl composition law to simple reflections

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Theorem I.2.6 and the first part of its proof, printed pp. 67–68, PDF
pp. 34–35) reduce the composition law \(I'_{w_1w_2}=I'_{w_1}I'_{w_2}\) of
the normalized intertwiners to \(I'_sI'_s=1\) for simple reflections
\(s\). They use the composition of standard integrals when lengths add
(Proposition I.2.3(a)) and the Coxeter presentation of the symmetric
group. This module carries out that reduction for the statement
`KPNormalizedWeylIntertwiningAtCover` (module
`Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningStatement`),
where all normalizing denominators are cleared. The proof here is an
induction on the length of \(w_1\) that works with the cleared identities
at all unramified parameters. It never divides by a denominator, so it
needs no generic parameters.

## Canonical scalar maps

`KPRegularizedFamiliesExist`: every inducing datum and every lift of a
permutation matrix have a regularized family
(`IsKPRegularizedIntegralFamily`) for the normalized Haar measure. This is
what `KPIntertwiningRationalityAtCover` provides.
`kpCanonicalScalarFamily hex X hg z` is the map on scalar functions
(`KPPrincipalSeriesIntertwiner.scalarOp`, module
`Langlands.Covering.KazhdanPatterson.KPCentralLiftIntertwiners`) of the
value at \(z\) of a family chosen through `hex`.

- `scalarOp_eq_kpCanonicalScalarFamily`: every regularized family with the
  normalized measure has the canonical maps. The normalized measure is
  unique (`eq_kpInversionMeasure`) and so is the family
  (`IsKPRegularizedIntegralFamily.unique`).
- `kpCanonicalScalarFamily_congr`: the maps depend only on the datum, the
  value of the lift and the permutation. This is used for lifts that are
  equal as group elements but written differently, such as
  \(g_1'(g_sg_2)\) and \((g_1'g_s)g_2\).
- `kpCanonicalScalarFamily_scalarValue`, `kpCanonicalScalarFamily_mem_range`,
  `kpCanonicalScalarFamily_smul`, `kpCanonicalScalarFamily_smul_apply`:
  values on scalar functions, images in the scalar functions of the
  twisted Weyl pullback, homogeneity.
- `kpCanonicalScalarFamily_comp_of_length_add`: Proposition I.2.3(a) for
  the maps, from `IsKPRegularizedIntegralFamily.comp_of_length_add` (module
  `Langlands.Covering.KazhdanPatterson.KPRegularizedIntertwinerComposition`).
  It is an exact identity of pole-cleared families: no denominators enter.
- `kpCanonicalScalarFamily_one`, `kpCanonicalScalarFamily_mul_inl`: lifts
  of the identity act by \(\varepsilon(\zeta)^{-1}\), and changing a lift
  by a coefficient \(\zeta\) multiplies the map by
  \(\varepsilon(\zeta)^{-1}\).

## The cleared cocycle relation

`KPCanonicalCocycleAt hμF hex m X h₁ h₂ h₁₂`: let \(g_1,g_2\) lift
\(w_1,w_2\), \(Q=X^{g_2}\), and write \(d\) and \(a\) for the normalizing
denominator at unramified twists and the normalization scale. For every
parameter \(z\) and every scalar function \(\varphi\) of the twist \(X_z\),
\[
d_{w_1}(Q_{z\circ w_2^{-1}})\,d_{w_2}(X_z)\,a_{w_1w_2}(X)\;
  \kappa_{X,g_1g_2}(z)\varphi
 =d_{w_1w_2}(X_z)\,a_{w_1}(Q)\,a_{w_2}(X)\;
  \kappa_{Q,g_1}(z\circ w_2^{-1})\,\kappa_{X,g_2}(z)\varphi ,
\]
with \(\kappa\) the canonical maps.
`KPCanonicalCocycleAt.congr` transports the relation along equalities of
permutations and of lifts.

- `kpCanonicalCocycleAt_one`: the relation holds when \(w_1=1\). Then
  \(g_1\) is a coefficient \(\zeta\), \(g_1g_2=g_2\zeta\), and both sides
  are \(\varepsilon(\zeta)^{-1}\) times the map of \(g_2\).
- `kpCanonicalCocycleAt_step_add`: let \(w_1=w_1's\) with lengths adding and
  \(\ell(sw_2)=\ell(s)+\ell(w_2)\). If the relation holds for
  \((g_1',g_sg_2)\), it holds for \((g_1'g_s,g_2)\). The map of
  \(g_1'g_s\) at \(Q\) is that of \(g_1'\) after that of \(g_s\), and the
  map of \(g_sg_2\) at \(X\) is that of \(g_s\) after that of \(g_2\)
  (Proposition I.2.3(a) twice). The denominators and scales split by
  `kpIntertwiningNormalizingDenominator_mul_of_length_add` and
  `kpIntertwiningNormalizationScale_mul_of_length_add` (module
  `Langlands.Covering.KazhdanPatterson.KPWeylCocycleFactors`). The two
  sides then agree by a linear combination of the hypothesis.
- `kpCanonicalCocycleAt_step_descent`: let \(w_1=w_1's\) as before and
  \(w_2=sw_2''\) with \(\ell(w_2)=1+\ell(w_2'')\). If the relation holds for
  \((g_1',g_s(g_sg_2''))\), and the rank-one relation holds for
  \((g_s,g_s)\) at \(Y=X^{g_2''}\), then the relation holds for
  \((g_1'g_s,g_sg_2'')\). Here \(g_sg_s\) lifts the identity, so it is a
  coefficient, with denominator and scale \(1\). The rank-one relation thus
  expresses \(a_s(Q)a_s(Y)\,\kappa_{Q,g_s}\kappa_{Y,g_s}\) as
  \(d_s(Q)d_s(Y)\varepsilon(g_sg_s)^{-1}\). The map of
  \(g_s(g_sg_2'')=g_2''(g_sg_s)\) is \(\varepsilon(g_sg_s)^{-1}\) times
  that of \(g_2''\). The relation follows by a linear combination of the
  two hypotheses with the coefficients \(d_s(Q)d_s(Y)\) and
  \(d_{w_1w_2}(X)a_{w_1'}(Q^{g_s})a_{w_2''}(X)\).
- `kpCanonicalCocycleAt_of_rankOne`: if the relation holds for all pairs of
  lifts of the same simple reflection, at every inducing datum, it holds
  for all pairs. The proof is by strong induction on \(\ell(w_1)\). For
  \(w_1\ne1\) choose a descent \(w_1=w_1's\)
  (`GeneralLinear.PositiveSpherical.exists_descent`,
  `permutationInversionCount_mul_simpleReflection`), a lift \(g_s\) of
  \(s\), and \(g_1'=g_1g_s^{-1}\). Whether \(s\) lengthens or shortens
  \(w_2\) on the left (`permutationInversionCount_simpleReflection_mul_of_lt`,
  `permutationInversionCount_simpleReflection_mul_of_gt`, through
  `permutationInversionCount_inv`) decides between the two steps. The
  induction starts at \(\ell(w_1)=0\), where \(w_1=1\)
  (`eq_one_of_permutationInversionCount_eq_zero`). A simple reflection is
  its own inverse (`simpleReflection_inv_eq`).

## The statement at the original data

- `scalarValue_eqNdrec_weylTwist`: scalar values of an intertwiner
  transported along an equality of inducing data, as in
  `kpUnramifiedIntertwinerAtOne`, are given by its map on scalar functions.
- `exists_scalarValue_eq_of_eq`, `kpUnramifiedRootCharacters_one`: at
  \(z=1\) the twist is the original datum (`unramifiedTwist_one`).
- `eq_smul_comp_of_kpCanonicalCocycleAt`: the cleared cocycle relation at
  \(z=1\) gives the operator identity
  \(d_1d_2a_{12}J_{12}=d_{12}a_1a_2\,(J_1'\circ J_2)\) of the statement, by
  comparing scalar values (`scalarValue_eqRec_comp`).
- `kpNormalizedWeylIntertwiningAtCover_of_rankOne`: from
  `KPIntertwiningRationalityAtCover` and the relation for lifts of the same
  simple reflection, with \(m=\mu_F(\mathcal O_F)\) in the scales,
  `KPNormalizedWeylIntertwiningAtCover` holds. The scales must use this
  mass: for \(m=0\) they vanish, and the relation for a pair of lifts of a
  simple reflection fails. This
  module does not prove the rank-one relation itself.
