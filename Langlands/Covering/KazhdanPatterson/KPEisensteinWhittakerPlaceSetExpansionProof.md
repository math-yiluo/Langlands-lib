# Proof of the finite expansion of the Whittaker coefficient of the Eisenstein series

`Langlands.KazhdanPatterson.kpEisensteinWhittakerPlaceSetExpansion` proves
`KPEisensteinWhittakerPlaceSetExpansionStatement.{u}`: on the number field cover of
\(\mathrm{GL}_r(\mathbb A_K)\) built from the Hilbert symbol, with the rational lift
`kpNumberFieldAdelicRationalLift`, for an injective \(\varepsilon\) and an additive Haar measure
\(\mu\) of covolume one, the Whittaker coefficient of the Eisenstein series of a flat family
\(f_{0,\nu}\) is a finite sum over the cosets
\(\widetilde H_{*,\mathbb A}(S)\backslash \widetilde H_{\mathbb A}(S)\) of coefficients
\(c_\nu(q)\), independent of the sections, times \(\Lambda_S\) at the coset representatives, for every
large finite set \(S\) of places and every \(\nu\) with
`IsKPEisensteinDominant (fun i => l i + (ν i).re)` (the range of absolute convergence). Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, express
the Whittaker coefficient \(\Psi^*\) on p. 120 as a sum over rational-torus classes of products of
local Jacquet integrals; the place-set cosets index their fixed-\(S\) formula for the theta residue
on p. 119. The finite place-set expansion is the regrouping of that series carried out here.

## Declarations

- `WeilHilbertSymbol.kpEisensteinWhittakerPlaceSetExpansionProperties_numberField`: on the cover
  `kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, with topological group structures on the
  local covers, lifted levels open at almost every place (`hOpen`), local projections that are
  local homeomorphisms (`hπ`), `hA` (\(a^n = 1\) on the roots of unity), any homomorphism \(\sigma\)
  from \(\mathrm{GL}_r(K)\) to the cover lifting the rational embedding (`hσ`), an injective
  \(\varepsilon\), and \(\mu\) with `IsCovolumeOneAdeleHaar μ`,
  `KPEisensteinWhittakerPlaceSetExpansionProperties D₀ c hOpen hπ hA σ hσ ε μ` holds.
- `kpEisensteinWhittakerPlaceSetExpansion : KPEisensteinWhittakerPlaceSetExpansionStatement.{u}`:
  the previous theorem for \(\sigma\) = `kpNumberFieldAdelicRationalLift` (with
  `kpNumberFieldAdelicProjection_rationalLift`) and the given \(\varepsilon\), \(\mu\).

## Proof

Fix \(\omega\), \(l\), \(H\), \(\omega'\) and \(\psi\) as in the statement. The inclusion of
\(\widetilde H_{*,\mathbb A}\) in the preimage of the diagonal torus
(`kpAdelicLocalProduct_le_kpAdelicTorusPreimage`, from the first condition of
`IsKPLocalMaximalAbelianFamily`) gives `hT`. Choose \(x_b\) with
\(\mathrm{coverMap}(x_b) = \sigma(P_{w_0})^{-1}\) (`coverMap_surjective`), and a finite set
\(T_\psi\) with \(\psi = 1\) on the adeles vanishing on \(T_\psi\) and integral elsewhere
(`exists_finset_addChar_eq_one_of_mem_kpAwayIntegralZeroAdeles`). Let \(S_0\) be the union of
the archimedean places, the finite set `kpStarExceptionalPlaces D₀ H` (places that are not tame or
where `liftedLevel v ⊓ kpLocalTorusPreimage D₀ v` is not contained in `H v`;
`kpStarExceptionalPlaces_finite`), \(T_\psi\), and the finitely many places where \(x_b\) is not in
the lifted level (a restricted product element). For \(S \supseteq S_0\): every place outside
\(S\) is tame, `H v` contains the integral torus there, \(\psi\) is trivial on
`kpAwayIntegralZeroAdeles S` (`kpAwayIntegralZeroAdeles_anti`), and \(x_b\) lies in the lifted
levels outside \(S\). The cosets are finite by `finite_kpPlaceSetTorusCosets`.

Fix \(\nu\) with `IsKPEisensteinDominant (fun i => l i + (ν i).re)`. Put
\(\Phi^s_v\) = `kpLocalSphericalVector D₀ hA v (H v) (kpLocalSphericalCharacter D₀ H hB ω' v)` and
let \(\Phi_v = \Phi^s_v\) if \(\Phi^s_v = 1\) on the lifted level at \(v\), and
\(\Phi_v = 1\) otherwise; then \(\Phi_v = 1\) on the lifted level at every place, and \(\Phi\)
does not depend on the sections. `exists_kpPlaceSetSplitIntegral_ne_zero` gives \(a'\) with
reference integral \(\kappa \ne 0\). For each class \(\tau\) of the rational torus modulo
`kpRationalPowerCenterTorus`, choose \(x_\tau\) with
\(\mathrm{coverMap}(x_\tau) = \sigma(\mathrm{diag}(\mathrm{out}\,\tau))\); its components lie in
the local torus preimages (`coverMap_mem_kpAdelicTorusPreimage_iff`,
`rational_mem_kpAdelicTorusPreimage`). Let \(\eta_\tau\) be the image under `coverMap` of the
restriction of \(x_\tau\) to \(S\), \(q_\tau\) = `kpPlaceSetCosetOf D₀ H S η_τ`, and
\[ \gamma_\tau = \frac{\texttt{kpPlaceSetSplitIntegral}\ \mu\ S\ a'\,
  (\texttt{kpAwayWhittakerFactor}\ D_0\ hA\ \Phi\ S\ \nu\ \psi\ (x_\tau x_b))}{\kappa}\cdot
  \texttt{kpStarTranslationFactor}\ D_0\ hB\ hT\ \omega'\ \nu\ S\ \eta_\tau , \]
and define \(c_\nu(q) = \sum_\tau [q_\tau = q]\,\gamma_\tau\) (a `tsum`). None of these depends on
\(f_0\), \(f\) or \(F\).

Now let \(f_0\), \(f\) and \(F\) satisfy the hypotheses. By
`kpBorelWhittakerCoefficient_kpEisensteinSeries_eq_tsum_kpJacquetIntegral` the Whittaker
coefficient is \(\sum_\tau J_\tau\), with \(J_\tau\) the Jacquet integral of \(f_\nu\) at
\(\sigma(\mathrm{diag}(\mathrm{out}\,\tau))\). The family \(J\) is summable by
`summable_kpJacquetIntegral`, with the domination bound of
`exists_tsum_enorm_flatBorelFamily_le_of_pureTensor` and the continuity of \(f_\nu\)
(`continuous_flatBorelFamily`); the rational torus classes are countable because \(K\) is. By
`tsum_eq_finsum_tsum_ite_mul` it remains to show \(J_\tau = \gamma_\tau\,
\Lambda_S(f_\nu, \mathrm{out}(q_\tau))\) for every \(\tau\).

If \(f \circ \mathrm{coverMap}\) vanishes identically, then \(f_\nu = 0\) (`coverMap` is
surjective) and both sides are \(0\). Otherwise, \(f\) is genuine: \(f(\iota(a) e) = \varepsilon(a)
f(e)\), from the induced law at the central elements \(\iota(a)\), where \(\omega' = \omega\) on
\(\widetilde H_{n,\mathbb A}\widetilde Z_{\mathbb A}\), \(\omega(\iota(a)) = \varepsilon(a)\) and
\(\delta_B^{1/2}(\iota(a)) = 1\). Then
`kpNumberField_eq_kpLocalSphericalVector_of_pureTensor` gives \(F_v = \Phi^s_v\) for
\(v \notin S\); as \(F_v = 1\) on the lifted level, \(\Phi_v = \Phi^s_v = F_v\) there. With
\(\mathrm{coverMap}(x_\tau) = \sigma(\mathrm{diag}(\mathrm{out}\,\tau))\),
`kpJacquetIntegral_eq_mul_kpPlaceSetWhittakerIntegral_out` (applied with the additive Haar
property of \(\mu\), `hT`, the places of \(S\), the pure tensor \(F\), the induced law of \(f\),
\(x_\tau\), \(x_b\), \(a'\) and \(\kappa \neq 0\)) is exactly the required identity.
