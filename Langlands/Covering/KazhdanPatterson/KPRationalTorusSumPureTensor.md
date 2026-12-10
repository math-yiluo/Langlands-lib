# The sum over the rational torus of an induced pure tensor

In Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHES 59 (1984), §II.1, printed
p. 109 (PDF p. 76), a function \(f \in \mathcal F_*(\omega')\) induced from a quasicharacter
\(\omega'\) of \(\tilde H_{*,\mathbb A}\) gives the function
\[ f_0(g) = \sum_t f(\sigma(t)\,g) \]
of \(\mathcal F_0(\omega)\), the sum running over the rational diagonal torus modulo
\(H^*_{n,K} Z^*_K\). In §II.2, printed p. 118 (PDF p. 85), this map
\(\mathcal F_*(\omega') \to \mathcal F_0(\omega)\) is the map \(J\) through which the residue
\(f \mapsto \theta(f_0)\) is considered. This module proves that \(f_0\) lies in
\(\mathcal F_0(\omega)\) =
`kpEisensteinSections D c σ hOpen hπ hA hσ ω` (module `KPEisensteinSeries`), first for any \(f\)
whose contributing classes are locally finite, and then, on the number field cover, for pure
tensors that are spherical outside a finite set of places.

Notation: \(p\) = `kpNumberFieldAdelicProjection D`; \(\sigma\) is a lift of \(\mathrm{GL}_r(K)\) with
\(p\circ\sigma\) the inclusion of rational points (`hσ`); \(\mathrm{diag}(t)\) =
`GroupScheme.GeneralLinear.diagonalMatrixUnits K t` for \(t \in (K^\times)^r\); the sum runs over
\(q \in (K^\times)^r/\)`kpRationalPowerCenterTorus D c σ` with the representatives
`Quotient.out q`, and is written \(\sum_q f(\sigma(\mathrm{diag}(t_q))\,g)\) as a `tsum`.

## Results

For restricted product cocycle data `D` of the adelic group with coefficients \(A\):

- `eventually_tsum_rationalTorus_eq_sum hQ₀ hloc`: if \(Q_0\) is a finite set of classes and, for
  \(x\) near \(g_0\), every \(t\) with \(f(\sigma(\mathrm{diag}(t))\,x) \neq 0\) has its class in
  \(Q_0\), then near \(g_0\) the sum equals the finite sum over \(Q_0\).
- `apply_rationalTorus_mul_eq_of_mem hσ hB hlaw hω' ht e`: let \(H_s\) be a subgroup of the preimage
  of the Borel subgroup and \(f\) satisfy \(f(m e) = \omega'(m)\,\delta_B^{1/2}(m)\,f(e)\) for
  \(m \in H_s\). If \(\omega'\) is trivial at every element of \(H_s\) equal to some
  \(\sigma(\mathrm{diag}(t))\), then \(f(\sigma(\mathrm{diag}(t))\,e) = f(e)\) whenever
  \(\sigma(\mathrm{diag}(t)) \in H_s\).
- `tsum_rationalTorus_mem_kpEisensteinSections hσ hB hOpen hπ hA ω hc hω' hcent hf hloc`: let
  \(\omega\) be a character of \(\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\) =
  `kpPowerCenterPreimage D c` and \(\omega'\) a character of \(H_s \supseteq\)
  `kpPowerCenterPreimage D c` with `IsKPStarCharacter D c σ Hs hc ω ω'`. Suppose the elements of
  `kpPowerCenterPreimage D c` commute with every \(\sigma(\mathrm{diag}(t))\) (`hcent`), \(f\) lies
  in `borelInducedFunctions p (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) Hs hB ω'`, and
  near every point \(g_0\) the contributing classes lie in a finite set (`hloc`). Then
  \(g \mapsto \sum_q f(\sigma(\mathrm{diag}(t_q))\,g)\) lies in `kpEisensteinSections D c σ hOpen hπ hA hσ ω`.

On the number field cover \(D_0\) = `kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` (namespace
`WeilHilbertSymbol`, under `hcoeff`, which identifies the Steinberg coefficients with the inverse
local Hilbert pairings), with local topologies for which the lifted levels are open at almost all
places (`hOpen`) and the local projections are local homeomorphisms (`hπ`):

- `WeilHilbertSymbol.exists_finite_rationalTorus_support_of_pureTensor`: let \(H\) satisfy
  `IsKPLocalMaximalAbelianFamily D₀ H`, \(\chi_v\) characters of \(H_v\), \(S\) a finite set of
  places outside which every place is tame and \(\tilde K_v \cap \tilde H_v \le H_v\) (with
  \(\tilde K_v\) = `D₀.liftedLevel v` and \(\tilde H_v\) = `kpLocalTorusPreimage D₀ v`), and
  \(f(\mathrm{coverMap}(x)) = \prod^{f}_v F_v(x_v)\) with \(F_v = 1\) on \(\tilde K_v\) and
  \(F_v\) = `kpLocalSphericalVector D₀ hA v (H v) (χ v)` for \(v \notin S\). Then for every
  \(g_0\) there is a finite set \(Q_0\) of classes such that, for \(x\) near \(g_0\), every \(t\) with
  \(f(\sigma(\mathrm{diag}(t))\,x) \neq 0\) has its class in \(Q_0\).
- `WeilHilbertSymbol.tsum_rationalTorus_mem_kpEisensteinSections_of_pureTensor`: let \(\varepsilon\)
  be an injective character of the \(n\)-th roots of unity with
  `IsKPEisensteinCharacter D₀ c σ ε ω`, \(H\) as above, \(\omega'\) a character of
  \(\tilde H_{*,\mathbb A}\) = `kpAdelicLocalProduct D₀ H` with
  `IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hcH ω ω'`, and \(f\) in
  `borelInducedFunctions p (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ)
  (kpAdelicLocalProduct D₀ H) hB ω'`. Suppose \(S\) is a finite set of places,
  \(f(\mathrm{coverMap}(x)) = \prod^{f}_v F_v(x_v)\) for local functions with \(F_v = 1\) on
  \(\tilde K_v\) for \(v \notin S\), and \(f\) is right invariant under
  `(D₀).liftedLevelAway S`. Then \(g \mapsto \sum_q f(\sigma(\mathrm{diag}(t_q))\,g)\) lies in
  `kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω`.
- `WeilHilbertSymbol.rationalTorus_locallyFinite_of_pureTensor`: under the hypotheses of the
  previous result, for every \(g_0\) there is a finite set \(Q_0\) of classes such that for
  \(x\) near \(g_0\) every \(t\) with \(f(\sigma(\mathrm{diag}(t))\,x) \neq 0\) has its class in
  \(Q_0\) (the hypothesis `hloc` of `tsum_rationalTorus_mem_kpEisensteinSections`).
- `WeilHilbertSymbol.finite_support_rationalTorus_of_pureTensor`: under the same hypotheses, for
  every \(g\) the function \(q \mapsto f(\sigma(\mathrm{diag}(t_q))\,g)\) on the classes has finite
  support; in particular the sum over the rational torus is a finite sum and is additive in \(f\).

## Proofs

`eventually_tsum_rationalTorus_eq_sum`: near \(g_0\) the summand vanishes at every class outside
\(Q_0\), since `QuotientGroup.out_eq'` returns the class of the representative; then `tsum_eq_sum`.

`apply_rationalTorus_mul_eq_of_mem`: the transformation law at \(m = \sigma(\mathrm{diag}(t))\),
with \(\omega'(m) = 1\) and \(\delta_B^{1/2}(m) = 1\) because \(p(m)\) is rational
(`borelHalfModulus_eq_one_of_map_eq_rational`).

`tsum_rationalTorus_mem_kpEisensteinSections`: by the first result, near every point the sum is a
finite sum of the left translates \(x \mapsto f(\sigma(\mathrm{diag}(t_q))\,x)\). The conditions
defining `kpEisensteinSections` are then checked one by one.

- Continuity, the archimedean smooth slices and finite level are local or right-translation
  conditions, inherited from \(f\) by the finite sums (the slice of the sum at \(e\) is the sum of
  the slices of the translates at \(\sigma(\mathrm{diag}(t_q))\,e\)).
- The law under `kpPowerCenterPreimage D c`: by `hcent` the element \(m\) moves past
  \(\sigma(\mathrm{diag}(t_q))\), the law of \(f\) under \(H_s\) applies, and
  `IsKPStarCharacter` gives \(\omega'(m) = \omega(m)\).
- Invariance under the lifted unipotent radicals: conjugating a lifted unipotent element by
  \(\sigma(\mathrm{diag}(t_q))\), which lies over the rational torus
  (`rational_mem_kpAdelicTorusPreimage`), gives another lifted unipotent element
  (`UnipotentLiftFamily.mul_lift_mul_inv`), under which \(f\) is invariant.
- Invariance under the rational torus: for \(s \in (K^\times)^r\), each representative
  \(t_{qs}\) differs from \(t_q s\) by an element \(z\) of `kpRationalPowerCenterTorus D c σ`,
  whose image \(\sigma(\mathrm{diag}(z))\) lies in `kpPowerCenterPreimage D c` \(\le H_s\), so
  `apply_rationalTorus_mul_eq_of_mem` and the triviality of \(\omega'\) on rational elements in
  `IsKPStarCharacter` remove it. The sum at \(\sigma(\mathrm{diag}(s))\,e\) is therefore the sum at
  \(e\) reindexed by the bijection \(q \mapsto q\,[s]\) (`Equiv.tsum_eq`).

`WeilHilbertSymbol.exists_finite_rationalTorus_support_of_pureTensor`: write
\(g_0 = \mathrm{coverMap}(x_0)\) and let \(T\) be the finite set of finite places lying in \(S\) or
at which \(x_0\) leaves the lifted level. The set of \(x\) with \(p(g_0^{-1}x)\) integral at all
finite places (in `FiniteAdelicGL.standardIntegral K r`) is a neighbourhood of \(g_0\), since \(p\)
is continuous. For such \(x\), the image of \(p(x)\) at every finite place \(w \notin T\) is a
product of two integral matrices, hence lies in the level `adelicTameLinearLevel` at \(w\). If
\(f(\sigma(\mathrm{diag}(t))\,x) \neq 0\), `mem_powerSelmer_of_pureTensor_ne_zero` (module
`KPStarSectionSelmerSupport`) puts the ratios \(t_i/t_j\) and the powers
\(t_i^{r-1+2rc}\) into the power Selmer group of \(T\). The classes modulo
`torusScalarPowerSubgroup c n r` of such \(t\) form a finite set
(`finite_image_mk_torusScalarPowerSubgroup`, module `TorusPowerSelmerFinite`), and \(Q_0\) is its
image in the quotient by `kpRationalPowerCenterTorus D₀ c σ`, which contains
`torusScalarPowerSubgroup c n r` (`torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus`).

`WeilHilbertSymbol.rationalTorus_locallyFinite_of_pureTensor`: if \(f\) vanishes identically,
\(Q_0 = \emptyset\) works, since every point of the cover is in the image of `coverMap`. Otherwise the transformation law
under the coefficients gives \(f(\iota(a)\,e) = \varepsilon(a)\,f(e)\). Enlarge \(S\) to
\(S' = S \cup\) `kpStarExceptionalPlaces D₀ H`, a finite set (`kpStarExceptionalPlaces_finite`,
module `KPStarSectionDomination`); outside \(S'\) every place is tame with
\(\tilde K_v \cap \tilde H_v \le H_v\), and
`kpNumberField_eq_kpLocalSphericalVector_of_pureTensor` (module `KPMaximalAbelianSphericalFactors`)
identifies \(F_v\) with the spherical vector of `kpLocalSphericalCharacter D₀ H hB ω' v`.
`exists_finite_rationalTorus_support_of_pureTensor`, applied with \(S'\), gives the local
finiteness.

`WeilHilbertSymbol.tsum_rationalTorus_mem_kpEisensteinSections_of_pureTensor`: the elements of
`kpPowerCenterPreimage D₀ c` commute with the images of rational diagonal matrices
(`kpPowerCenterPreimage_commute_of_hcoeff`, module
`KPExceptionalLongResidueLocalFactorizationProof`), so `tsum_rationalTorus_mem_kpEisensteinSections`
applies with the local finiteness of `rationalTorus_locallyFinite_of_pureTensor`.

`WeilHilbertSymbol.finite_support_rationalTorus_of_pureTensor`: the local finiteness at \(g\),
evaluated at \(x = g\), puts every class \(q\) of the support into \(Q_0\), because the class of
the representative \(t_q\) is \(q\) (`QuotientGroup.out_eq'`).
