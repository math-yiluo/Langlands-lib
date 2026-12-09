# The unitary spectral transform on `[G]`

Module `Langlands.Global.AdelicRelativeSpectralTransformStatement` states
three propositions as definitions and supplies no proof:

- `Langlands.Global.RelativeSpectralTransformStatement`, the spectral
  transform on `[G] = A_G G(F) \ G(𝔸)` as an exact linear isometry onto
  `L²_𝒫([G])` for coordinates compatible with the Haar measures;
- `Langlands.Global.RelativeSpectralTransformScaleStatement`, the same for
  arbitrary coordinates, up to a positive constant;
- `Langlands.Global.RelativeSpectralChartExistenceStatement`, the existence
  of compatible coordinates.

The spaces they use are defined in
`Langlands.Global.AdelicRelativeSpectralTransformSpaces` (see its Markdown,
which also relates the measures to Getz–Hahn's `dλ`).

## Sources

- J. Getz and H. Hahn, *An introduction to automorphic representations*
  (2024), registered as `getz-hahn-2024-automorphic-representations`, §10.5,
  pp.281–282 (PDF pages 293–294): the families (10.22) on `i(𝔞_M^G)^*`, the
  weights `n_P` (10.23), the integral
  `∑_P n_P⁻¹ ∫_{i(𝔞_M^G)^*} E(x, F_P(λ), λ) dλ ∈ L²([G])` (10.24),
  `L²_𝒫([G])` as the closure of the span of these integrals over compactly
  supported `F`, and Theorem 10.5.1 (`L²([G]) = ⊕_𝒫 L²_𝒫([G])`), "this is
  [Art05, Theorem 7.2], except that Arthur decomposes `L²(G(F) \ G(𝔸))`
  whereas we have decomposed `L²([G])`".
- J. Arthur, *An introduction to the trace formula*, in: Harmonic Analysis,
  the Trace Formula, and Shimura Varieties, Clay Math. Proc. 4 (2005),
  registered as `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
  Theorem 7.2, printed p.35 (PDF page 47): (a) `M(s, λ)` is unitary on
  `i𝔞_P^*`; (b) the map `F ↦ ∑_P n_P⁻¹ ∫_{i𝔞_P^*} E(x, F_P(λ), λ) dλ`,
  defined on smooth compactly supported `F_P` with values in a
  finite-dimensional subspace of `H_P^0`, extends to a unitary map from
  `L̂_𝒫` onto `L²_𝒫(G(F) \ G(𝔸))`.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, §3, p.314
  (PDF page 323): the families indexed by the standard parabolics
  `P ⊇ P₀`, the weight `|P(M_P)|⁻¹`, and Theorem 2 (the isometry).

## Statements

### `RelativeSpectralTransformStatement`

The data, for a number field `F : Type`:

- `G` connected reductive and a finite type `I`; for each `i : I` a
  parabolic `p i : P i → G` with geometric unipotent radical `iU i`, Levi
  `l i`, Levi decomposition `M i ⋉ U i ≅ P i`, presentation
  `r i : ParabolicRootPresentation (p i) (l i) (a i)` and Levi projection
  `π i` with `l i ≫ π i = 𝟙`, with the same instance hypotheses as
  `SpectralTransformStatement`;
- `K` maximal compact with `P i(𝔸)K = G(𝔸)` for every `i`, a closed matrix
  embedding `rho` and the smooth-structure data `hsmooth`, `hcalc`;
- a minimal parabolic `p₀ : P₀ → G` with `P₀(𝔸)K = G(𝔸)` and
  `P₀ ⊆ P i` for every `i`, so that the `P i` are standard, as in
  `SpectralDecompositionStatement`;
- Haar measures `μM i` with `IsIwasawaCompatibleMeasure`, coordinates
  `e i : ℝ^{n i} ≃ X^*(P i) ⊗ ℝ` and continuous compactly supported weights
  `β i ≥ 0` with `∫ β i = 1`, which define `H_{P i}`;
- coordinates `eG : ℝ^{nG} ≃ 𝔞_G^*` and `κ : ℝ≥0`, `κ ≠ 0`, with
  `IsSplitCentreChart hG eG κ` (the Haar measure of `A_G` is `κ` times
  Lebesgue measure in the coordinates of `𝔞_G` dual to `eG`), and
  `er i : ℝ^{m i} ≃ (𝔞_{M i}^G)^*` with
  `IsRelativeParameterChart (p i) eG (er i) (e i)`;
- for each pair `(i, i')` a finite type `T i i'` and pairs
  `(w i i' t, cw i i' t)` with `IsWeylConjugation`, such that
  `t ↦ weylParameter (l i) (cw i i' t) (π i')` is a bijection onto
  `weylParameterSet (p i) (l i) (p i') (l i') (π i')`, that is
  `Ω(P i, P i')`, and `T i i'` nonempty for all `i, i'` (the `P i` are
  pairwise associate);
- maps `τ i i' t : ℝ^{m i} → ℝ^{m i'}` with
  `er_{i'}(τ i i' t y) = realWeylParameter (l i) (cw i i' t) (π i') (er_i y)`
  (the coordinate form of `λ ↦ wλ`), preserving Lebesgue measure (`hτ`);
- operators `Mop i i' t x : H_{P i} →L[ℂ] H_{P i'}` with
  `IsImaginaryIntertwiningOperator … (Mop i i' t)`, that is
  `Mop i i' t x = M(w i i' t, i e_i(x))`.

Let `nP i = ∑ i', |T i i'|` and
`L̂ = relativeSymmetricFamilySpace … κ hκ T er τ hτ Mop`, with
`dλ = κ • spectralMeasure (m i)` and the norm
`‖Φ‖² = ∑ i, (nP i)⁻¹ ∫ ‖Φ_i(y)‖² dλ(y)`. Then there
is a linear isometry `Ē : L̂ →ₗᵢ[ℂ] L²([G], canonicalMeasure F G)` such that

- the span of the `Φ ∈ L̂` that are smooth compactly supported families
  (`IsRelativeSmoothCompactFamily`) is dense in `L̂`;
- for every such `Φ`, with `Φ_i(y)` the class of the restriction of
  `∑ j, c i j y • v i j`, and every choice of Eisenstein continuations
  `E i j`, meromorphic with domain `D i ⊇ i(X^*(P i) ⊗ ℝ)` and equal to
  `(hK i).eisensteinSeries (v i j)` for `Re λ` sufficiently regular,
  `Ē Φ` is almost everywhere the function
  `y ↦ ∑ i, (nP i)⁻¹ ∫ ∑ j, c i j x · E i j (i er_i(x)) (y.out) d(κ • spectralMeasure (m i))(x)`
  on `[G]`;
- for every `i`, the range of `Ē` is
  `parabolicSpectrum (hK i) rho hsmooth hcalc (iU i) (l i) (r i) (hA i) (hT i)`.

### `RelativeSpectralTransformScaleStatement`

The same data without `eG` and the two chart hypotheses, and with
`dλ = spectralMeasure (m i)` (the family space with scalar `1`): `er i`
are arbitrary coordinates of `(𝔞_{M i}^G)^*` and `e i` arbitrary
coordinates of `X^*(P i) ⊗ ℝ`, still with `τ i i' t` preserving Lebesgue
measure. Then there are a real `κ > 0` and a linear isometry
`Ē : L̂ → L²([G])` with the same density and range, such that `κ · Ē Φ` is
almost everywhere the integral above (with `dλ = spectralMeasure (m i)`)
for every smooth compactly supported `Φ`. The constant `κ` here is unrelated
to the scalar of `IsSplitCentreChart`.

### `RelativeSpectralChartExistenceStatement`

For the data of the first statement up to and including the enumerations
`(w i i' t, cw i i' t)` (without `K`, the measures, `e i`, `β i` and the
nonemptiness of `T i i'`), there are `eG` and `κ ≠ 0` with
`IsSplitCentreChart hG eG κ`, `m i`, `n i`, `er i` and `e i` with
`IsRelativeParameterChart (p i) eG (er i) (e i)`, and maps `τ i i' t` with
`er_{i'}(τ i i' t y) = w(er_i(y))` that preserve Lebesgue measure. So the
hypotheses of `RelativeSpectralTransformStatement` on coordinates can be
met for every such family.

## Correspondence with the source

- The space. Getz–Hahn's families `F_P : i(𝔞_M^G)^* → Ind_P^G(L²_disc([M]))`
  are the elements of `relativeSpectralFamilySpace`, in the coordinates
  `λ = i er_i(y)`; `H_{P i}` is `Ind_P^G(L²_disc(A_M M(F) \ M(𝔸)))`, the
  completion of Lapid's `A^2_P` (Markdown of
  `Langlands.Global.AdelicSpectralTransformSpaces`). The Weyl condition
  `F_{P'}(wλ) = M(w, λ)F_P(λ)` cuts out `relativeSymmetricFamilySpace`.
  The operator `M(w, λ)` at `λ ∈ i(𝔞_M^G)^* ⊆ i𝔞_P^*` is the operator of
  Arthur's Theorem 7.2(a) at that point, `Mop i i' t ((e i)⁻¹(er_i y))`.
  Under the chart hypotheses the Weyl elements fix `p^*(𝔞_G^*)` (characters
  of `G` are invariant under conjugation and trivial on `U`), so the
  coordinate changes `hw` of `SpectralTransformStatement` preserve Lebesgue
  measure, and its part 1 (proved as `spectralTransform`) supplies such
  operators: the first statement is not vacuous in `Mop`.
- The weights. `nP i = ∑ i', |Ω(P i, P i')|` is Getz–Hahn's `n_P` (10.23)
  for the family. When the family is the set of standard parabolics
  `P ⊇ P₀` of one association class, `n_P = |P(M_P)|`, the number of
  parabolics with Levi component `M_P`, through the bijection
  `(P', s) ↦ w_s⁻¹ P' w_s`; this is Lapid's weight `|P(M_P)|⁻¹`. The
  statement allows any nonempty finite family of pairwise associate
  standard parabolics, repetitions included. Since `Ω(P, P')` is a torsor
  under `Ω(P, P)` for associate `P, P'`, `nP i = |I| · |Ω(P, P)|` and
  `∑ i, (nP i)⁻¹ |Ω(P, P)| = 1`, the identity behind the isometry; the
  range is the same space for every such family.
- The map. Getz–Hahn's integral (10.24) on the compactly supported smooth
  families: for `F_P(λ) = ∑ j, c_j(λ) v_j`,
  `E(x, F_P(λ), λ) = ∑ j, c_j(λ) E(v_j, λ)(x)`, with the Library's
  `eisensteinSeries` in Lapid's normalization and the continuation to
  `i𝔞_P^*` entered through every meromorphic `E i j` that agrees with the
  convergent series for `Re λ` sufficiently regular and is holomorphic on a
  domain containing `i𝔞_{P i}^*`, as in `SpectralTransformStatement`. The
  integral runs over `i(𝔞_{M i}^G)^*` only, and its value is read at
  representatives `y.out ∈ G(𝔸)` of `y ∈ [G]`. For `λ ∈ i(𝔞_M^G)^*` the
  convergent series `E(v, λ)` is left `A_G G(F)`-invariant: `v ∈ A^2_P`
  transforms under the split component by `e^{⟨ρ_P, H_P⟩}`
  (`IsSplitComponentEquivariant`), and `ρ_P` and `λ` vanish on `H_P(A_G)`;
  the continuations inherit the invariance as in
  `SpectralTransformStatement`, so the function is well defined on `[G]`.
- The range. Getz–Hahn's `L²_𝒫([G])` is the closure of the span of the
  integrals (10.24); the Library's `parabolicSpectrum` of `P` is the
  closure of the span of the wave packets of `P` over `i(𝔞_M^G)^*`
  (`IsRelativeWavePacket`). The statement asserts that the range of `Ē`
  equals `parabolicSpectrum` of each `P i` of the family, hence of the
  association class.
- The measures. `canonicalMeasure F G` on `[G]` and `dλ` are related as in
  the Markdown of the spaces module, section "Measures and Getz–Hahn's
  `dλ`": under `IsSplitCentreChart` and `IsRelativeParameterChart`,
  `dλ = κ • spectralMeasure (m i)` is the measure for which the integral
  (10.24) is an isometry. The scalar `κ` makes the hypotheses satisfiable
  for every connected reductive `G`: when `A_G` is trivial, `𝔞_G = 0` has
  no coordinates to rescale and `κ` is the total mass of the Haar measure of
  the trivial group `A_G` fixed by the Library.
  `RelativeSpectralTransformScaleStatement` takes `dλ = spectralMeasure (m i)`
  in arbitrary coordinates `e i` and `er i` (still with measure-preserving
  `τ i i' t`) and asserts that the integral is a positive multiple of an
  isometry, which is the statement of Getz–Hahn with an unnormalized `dλ`.
  For `m i ≥ 1` rescaling `er i` realizes every positive multiple of
  `spectralMeasure (m i)`. For `m i = 0` (the block `P = G`),
  `spectralMeasure 0` is the unit point mass in every coordinate system; any
  normalization that multiplies all the `dλ` by one factor `c > 0`
  multiplies the integral by `c` and the norm by `√c`, so it is covered by
  the same conclusion (Markdown of the spaces module, section "Measures and
  Getz–Hahn's `dλ`"). The Haar measure of `G(𝔸)` is Mathlib's
  `Measure.haar`; any other Haar measure is a positive multiple of it and
  multiplies the norm of `L²([G])` by a positive constant, which is again
  covered by the scaling.

## Composition with the spectral decomposition

`SpectralDecompositionStatement` (proved as `spectralDecomposition`)
writes `L²([G])` as the closure of the sum of the spaces
`parabolicSpectrum hK rho hsmooth hcalc iU l r hA hT` of the standard
parabolics `P ⊇ P₀`, with equal spaces for associate parabolics and
orthogonal spaces otherwise. The last conclusion of
`RelativeSpectralTransformStatement` is an equality with the same term
`parabolicSpectrum (hK i) rho hsmooth hcalc (iU i) (l i) (r i) (hA i) (hT i)`,
with the same `K`, `P₀`, `rho`, `hsmooth` and `hcalc`, so the range of the
transform of an association class is the summand of the decomposition for
that class with no further lemma.

## Route (explanatory)

The statements are not proved in this module. One route derives the
transform on `[G]` from Arthur's transform on `G(F) \ G(𝔸)`
(`spectralTransform`) by the decomposition `G(F) \ G(𝔸) = A_G × [G]`
(`principalQuotientProductEquiv`, measure preserving by
`principalQuotientProductMeasure`): under the charts, a family on
`i𝔞_P^* = i(𝔞_M^G)^* × i𝔞_G^*` that is a product of a family on
`i(𝔞_M^G)^*` and a profile on `i𝔞_G^*` has as Arthur transform the product
of the transform on `[G]` and the Fourier transform of the profile on
`A_G` (`WavePacketAmbientLiftStatement` and
`AmbientWavePacketProfileFourierInversionStatement`, proved as
`wavePacketAmbientLift` and `ambientWavePacketProfileFourierInversion`), and Plancherel on
`A_G` splits off the profile. The range is then identified with
`parabolicSpectrum` by its definition as the closed span of relative wave
packets.

## Scope

The statements do not assert that `Ē` intertwines the right regular
representation of `G(𝔸)` on `L²([G])` with `I_P(λ, y)`, nor the unitarity
or functional equations of the operators `Mop` (unitarity is
`IntertwiningImaginaryUnitarityStatement`, proved as
`intertwiningImaginaryUnitarity`). They are stated for one
association class at a time (all `T i i'` nonempty); the decomposition of
`L²([G])` over the classes is `SpectralDecompositionStatement`.
