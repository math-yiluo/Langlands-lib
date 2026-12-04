# The canonical tame extension of an unramified central character

This module proves the canonical-extension paragraph of Kazhdan–Patterson §I.1 (p. 60).
Let \(\omega\) be an unramified, normalized genuine character of the centre of the covered
torus \(\widetilde H\). Then \(\omega\) has exactly one extension to the tame inducing
subgroup \(\Omega_*\) = `kpTameInducingSubgroup σ c` that is trivial on \(\Omega_*\cap K^*\).
The source states this without proof. The argument below writes \(\Omega_*\) as the product of
the centre of \(\widetilde H\) with \(\Omega_*\cap K^*\). It then shows that \(\omega\) is
trivial on the overlap.

Throughout, \(\sigma\) is a central `rootsOfUnity n F`-valued cocycle on \(\mathrm{GL}_r(F)\)
whose values on diagonal matrices are `torusPairing H c` (hypothesis `hσ`). `torusUnits σ`
gives the diagonal coordinates of an element of the covered torus
`leviPreimage (singletons r) σ`, and \(K^*\) is `D.lift.range` for a splitting `D` satisfying
`IsKPNormalizedIntegralSplitData`.

## Commutators in the covered torus

- `torusSection σ t` is the distinguished lift `sectionMap σ (diagonalUnits t)`, viewed in the
  covered torus. `torusUnits_torusSection` and `torusUnits_surjective` record that it is a
  section of the coordinates, and `torusUnits_eq_iff` says the coordinates are determined by
  the projection.
- `commutatorElement_leviPreimage`: the commutator of \(x,y\) in the covered torus is the
  coefficient `torusCommutatorPairing H c` of their coordinates. This is the commutator
  formula \(\{g,g'\}=(g,g')(g',g)^{-1}\) of §0.3 (p. 53), obtained from
  `CentralTwoCocycle.commutator_of_commute` and `hσ`.
- `commute_leviPreimage_iff`, `isMulCommutative_iff_isTorusIsotropic`: a subgroup of the
  covered torus is commutative exactly when its image in the diagonal group is isotropic.
- `isMaximalCommutative_comap_torusUnits`: the preimage of a maximal isotropic subgroup of the
  diagonal group is maximal commutative.

## Extension of a central character

`exists_unique_extension_of_central_mul` is a statement about abstract groups. Let \(\iota\)
map a group \(Z\) into the centre of \(G\), and let \(J\le G\). Suppose every element of \(G\)
has the form \(\iota(z)k\) with \(k\in J\), and \(\omega\colon Z\to M\) is trivial on
\(\iota^{-1}(J)\). Then \(\omega\) has exactly one extension \(\chi\) along \(\iota\) that is
trivial on \(J\), namely \(\chi(\iota(z)k)=\omega(z)\).

## Integral elements

- `mem_unitGroup_iff_valuation`, `mem_unitGroup_iff_mem_ringOfIntegers`: a unit of \(F\) is an
  integral unit exactly when it and its inverse are integral.
- `mem_unitGroup_of_pow_mem`: if a positive power of \(x\in F^\times\) is an integral unit,
  so is \(x\).
- `diagonalUnits_mem_integralSubgroup_iff`, `diagonalUnits_mem_base`: a diagonal matrix lies
  in \(\mathrm{GL}_r(\mathcal O_F)\) exactly when its entries are integral units.
- `sectionMap_diagonalUnits_mem_range`: by the diagonal clause of the normalized splitting,
  the distinguished lift of an integral diagonal matrix lies in \(K^*\).
- `torusUnits_mem_unitGroup_of_mem_range`: an element of the covered torus in \(K^*\) has
  integral unit coordinates.
- `eq_one_of_mem_range_of_projection_eq_one`: \(K^*\) meets the kernel of the projection
  trivially.

## The centre of the covered torus and the tame subgroup

- `mem_center_leviPreimage_iff`: an element of the covered torus is central exactly when its
  coordinates lie in `torusRadical H c`.
- `const_pow_mem_torusRadical`: scalars with entries \(a^{e}\),
  \(e=n/\gcd(n,r-1+2rc)\), lie in the radical, using the skew symmetry `hskew` of \(H\).
  That \(n\)-th powers lie in the radical is the Library lemma `pow_mem_torusRadical` of
  `Langlands.Covering.KazhdanPatterson.KPWeylStabilizer`.
- `torusSection_mem_kpTameInducingSubgroup`: the lift of an integral diagonal matrix lies in
  \(\Omega_*\).
- `exists_mem_center_mul_torusSection`: every element of \(\Omega_*\) is a central element
  times the lift of an integral diagonal matrix. If the coordinates are
  \(\delta t_i\) with \(\delta=u_0a^{e}\in\Gamma_2\) and \(t_i=u_ib_i^{n}\in\Gamma_1\), the
  quotient by `torusSection σ (u₀ uᵢ)` has coordinates \(a^{e}b_i^{n}\), which lie in the
  radical.
- `centralCharacter_eq_one_of_mem_range`: an unramified normalized \(\omega\) is trivial on
  the central elements of the covered torus lying in \(K^*\). Let \(z\) be such an element
  with coordinates \(t\). The coordinates are integral units and lie in the radical. With
  \(\delta=\det(t)^{2c+1}\), `mem_torusRadical_iff_coordinate` and the radical hypothesis
  `hrad` (the left radical of \(H\) is \((F^\times)^n\)) give integral units \(v_i\) with
  \(t_i=\delta v_i^{\,n}\). The lift of the scalar \(\delta\) is central in the ambient cover
  (`scalarLift_mem_center_iff`) and lies in \(K^*\), so \(\omega\) is trivial on it because
  \(\omega\) is normalized. \(\omega\) is trivial on `kpTorusPowerSection` of \(v\) because
  \(\omega\) is unramified. Both factors and \(z\) lie in \(K^*\), and \(z\) has the same
  projection as their product, so \(z\) is that product.

## The canonical extension

- `isMaximalCommutative_kpTameInducingSubgroup`: suppose \(H\) is the Hilbert symbol
  `KTheory.hilbertNormResiduePairing hζ` or its inverse, and \(n\) is nonzero in the residue
  field. Then \(\Omega_*\) is maximal commutative. This combines
  `kpTameInducingSubgroup_eq_comap` and `kp_tame_diagonal_maximal_isotropic` (Proposition
  0.3.1) with `isMaximalCommutative_comap_torusUnits`.
- `existsUnique_isCanonicalTame`: assume \(\Omega_*\) is maximal commutative, \(H\) is skew,
  and its left radical is \((F^\times)^n\). Then for every continuous \(\omega\) with
  coefficient restriction \(\varepsilon\) that is unramified and normalized, there is
  exactly one `KPPrincipalSeriesCharacter` with central character \(\omega\) satisfying
  `IsCanonicalTame`. Apply `exists_unique_extension_of_central_mul` with \(G=\Omega_*\),
  \(Z\) the centre of \(\widetilde H\), and \(J=\Omega_*\cap K^*\). The decomposition is
  `exists_mem_center_mul_torusSection`, and the triviality on the overlap is
  `centralCharacter_eq_one_of_mem_range`. The extension has open kernel, since it is
  trivial on the open subgroup \(J\), and so it is continuous
  (`Weil.continuous_of_open_kernel`).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984):
§0.1, pp. 38–44, for the cover, its centre and the integral splitting; §0.3, pp. 52–56,
for the commutator pairing, and Proposition 0.3.1, pp. 55–56, for the tame maximal
isotropic subgroup; §I.1, pp. 59–60, for unramified and normalized characters and the
canonical extension. [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
