# Unit tests as matching tests at composite places

This module matches the unit functions at the places of Henniart–Herb,
*Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)*, §7.8
(printed pp. 170–171), where the cyclic algebra is a product of copies of a
field. Let \(E'/F\) be a cyclic extension of nonarchimedean local fields of
degree \(q\), and let \(E \simeq E'^{\,p+1}\) be a cyclic \(F\)-algebra of
degree \((p+1)q\). If the unit of \(G = \mathrm{GL}_{m(p+1)q}(F)\) matches
the unit of \(H' = \mathrm{GL}_{m(p+1)}(E')\), then it matches the unit of
\(H = \mathrm{GL}_m(E)\). In the source the first matching is the
fundamental lemma for \(E'/F\). Here it is a hypothesis. The source then
descends from \(H'\) to its Levi subgroup \(M' = \mathrm{GL}_m(E')^{p+1}\)
by the constant term, and the constant term of the unit of \(H'\) is the
unit of \(M'\) (printed p. 171). The source writes \(p\) copies of \(E'\);
here there are \(p+1\).

## Auxiliary results

- `reindex_mem_integralSubgroup_iff`: reindexing rows and columns by a
  bijection preserves the subgroup of matrices whose entries and inverse
  entries lie in a subring.
- `conj_mem_iff_of_mem`: if \(x \in K\) for a subgroup \(K\), then
  \(xgx^{-1} \in K\) if and only if \(g \in K\).
- `compositeBlockEquiv_eq_cyclicProductGLCoordinates`,
  `continuous_compositeBlockEquiv`, `continuous_compositeBlockEquiv_symm`:
  the block coordinates `compositeBlockEquiv hm c` from
  \(\mathrm{GL}_m(E)\) to \(M'\) agree pointwise with the topological group
  isomorphism `cyclicProductGLCoordinates c hc hi`. So they are continuous
  with continuous inverse when \(c\) and \(c^{-1}\) are continuous.

## Composite unit matching

`areWeightedTransferMatching_compositeUnit` works in the setting of
`areWeightedTransferMatching_compositeConstantTerm` (module
`Langlands.BaseChange.CyclicInductionCompositeConstantTermMatching`):

- the generators \(\sigma\) of \(E\) and \(\tau\) of \(E'\), and coordinates
  \(c : E \simeq E'^{\,p+1}\) that are continuous with continuous inverse
  and satisfy \(c(\sigma y)_j = c(y)_{j+1}\) for \(j < p\) and
  \(c(\sigma y)_p = \tau(c(y)_0)\);
- bases \(b\) of \(E\) and \(b'\) of \(E'\) over \(F\), a character \(\kappa\) of
  \(F^\times\) trivial on the norms from \(E'\), and \(e_0 \in E\) with
  \(\sigma e_0 = (-1)^{m((p+1)q-1)} e_0\);
- a conjugator \(x\) with
  \(\iota_b(\gamma) = x \cdot \mathrm{reindex}(\iota_{b'}(\mathrm{lev}(c(\gamma)))) \cdot x^{-1}\).

The theorem uses the weight \(\kappa \circ \det\) and adds the following
hypotheses:

- \(x \in \mathrm{GL}_{m(p+1)q}(\mathcal O_F)\);
- for all Haar measures on \(\mathrm{GL}_{m(p+1)q}(F)\) and on \(H'\) that
  give the integral points volume one, the unit of
  \(\mathrm{GL}_{m(p+1)q}(F)\) matches the unit of \(H'\) for
  \(\iota_{b'}\) and the factor
  `algebraInductionTransferFactor` of \(b'\), \(\kappa\), \(\tau\) and
  \(c(e_0)_0\);
- \(\mu_G\) and \(\mu_H\) are Haar measures on \(G\) and \(H\). \(\mu_G\)
  gives \(\mathrm{GL}_{m(p+1)q}(\mathcal O_F)\) volume one. \(\mu_H\) gives
  volume one to the set \(K_H\) of \(\gamma\) whose block coordinates
  `compositeBlockEquiv hm c γ` lie in `leviIntegralCompacts`, that is, in
  \(\mathrm{GL}_m(\mathcal O_{E'})^{p+1}\).

It concludes that the unit of \(G\) and the indicator of \(K_H\) match for
\(\iota_b\), \(\kappa \circ \det\), the factor `algebraInductionTransferFactor`
of \(b\), \(\kappa\), \(\sigma\), \(e_0\), and \(\mu_G\), \(\mu_H\).

### Proof

Let \(\Psi(g) = x \cdot \mathrm{reindex}(g) \cdot x^{-1}\), a topological
group isomorphism from \(\mathrm{GL}_{m(p+1)q}(F)\) to \(G\). Since
\(x\) is integral, \(\Psi(g)\) is integral exactly when \(g\) is. Hence the
pullback of the unit of \(G\) along \(\Psi\) is the unit of
\(\mathrm{GL}_{m(p+1)q}(F)\). The weight \(\kappa\circ\det\) is invariant
because \(\det \Psi(g) = \det g\). The measure
\(\mu_G' = \Psi^{-1}_*\mu_G\) is a Haar measure. It gives the integral
points volume one, and \(\Psi_*\mu_G' = \mu_G\). The block coordinates carry
\(\mu_H\) to a Haar measure on \(M'\) that gives
\(\mathrm{GL}_m(\mathcal O_{E'})^{p+1}\) volume one. By uniqueness of Haar
measure this is `orbitalDescentLeviHaar`. On \(H'\) take the Haar measure
`Measure.haarMeasure` normalized on the integral points, and let \(f'\) be
the unit of \(H'\) as a Schwartz–Bruhat function. The hypothesis gives the
matching of the two units for \(\mu_G'\) and this measure.
`areWeightedTransferMatching_compositeConstantTerm` then gives the matching
of the unit of \(G\) with the normalized constant term of \(f'\) composed
with the block coordinates. By `normalizedParabolicConstantTerm_unit`
(module `Langlands.BaseChange.NormalizedParabolicConstantTermUnit`) this
constant term is the indicator of \(\mathrm{GL}_m(\mathcal O_{E'})^{p+1}\).
Its composite with the block coordinates is the indicator of \(K_H\).

## Statement

`CyclicInductionCompositeUnitMatchingStatement` quantifies the theorem over
\(F\) in universe `u`, \(E\) in `v` and \(E'\) in `w`, over \(m > 0\),
\(p\), \(q\), and over Borel measurable structures on the five groups
involved. It assumes `IsModuleTopology F E'` and that \(E'\) is finite over
\(F\). `cyclicInductionCompositeUnitMatching` proves it by
`areWeightedTransferMatching_compositeUnit`.
