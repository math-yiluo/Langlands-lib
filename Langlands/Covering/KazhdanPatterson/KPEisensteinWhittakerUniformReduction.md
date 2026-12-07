# The Whittaker coefficients of the Kazhdan–Patterson Eisenstein series from uniform bounds

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction` proves
`kpEisensteinWhittakerContinuationProperties_of_uniform`: for a cover of `GL_r(𝔸_K)` given by
restricted-product cocycle data `D` with coefficients killed by `n`, with `𝔸_K / K` compact, the
uniform analytic properties of the continued Eisenstein series
(`KPEisensteinUniformHolomorphyProperties`, module
`Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyStatement`) imply the
continuation and the residue of their Whittaker coefficients
(`KPEisensteinWhittakerContinuationProperties`, module
`Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerContinuationStatement`), the first and
the third assertions of Theorem II.2.3 of Kazhdan and Patterson (*Metaplectic forms*, §II.2,
p. 121). The theorem has one more hypothesis `hlim`: at every exceptional quasicharacter, the
product `∏_{i<j} Λ i j (1 + n(ν_i - ν_j))` tends to a real number `a > 0` as `ν → 0` through the
points where every factor is analytic. This is the constant `a` of the third assertion.

For the cover of Kazhdan and Patterson built from their Hilbert symbol, `hlim` holds
(`kpWeil_tendsto_normalizingProduct`, module
`Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingLimit`), and
`kpEisensteinWhittakerContinuationStatement_of_uniform` concludes:

    KPEisensteinUniformHolomorphyStatement → KPEisensteinWhittakerContinuationStatement.

Kazhdan and Patterson write that the analytic properties of the Whittaker coefficient follow from
those of the Eisenstein series. The module carries this out: the Whittaker coefficient is an
integral over a set of finite measure contained in a compact set, and holomorphy and limits pass
through it under bounds uniform on compact sets.

## Analytic lemmas

- `isOpen_setOf_forall_analyticAt_affine` and `dense_setOf_forall_analyticAt_affine`: if every
  `Λ i j` (`i < j`) is meromorphic on `ℂ`, the set of `ν ∈ ℂʳ` at which every `Λ i j` is analytic
  at `b + n(ν_i - ν_j)` is open and dense. Near `ν₀`, along `ν₀ + z · (0, 1, …, r - 1)` with small
  `z ≠ 0`, every argument differs from its value at `ν₀` and lies in a punctured neighbourhood on
  which `Λ i j` is analytic.
- `continuous_of_locallyUniform`: let `H ν g` be holomorphic in `ν` on an open set `W`, bounded on
  `W × C` for every compact `C`, with `H ν` continuous for `ν` in a set `S` accumulating at
  `ν₀ ∈ W`. In a weakly locally compact space, `H ν₀` is continuous. The Cauchy estimate
  (`norm_fderiv_le_of_forall_norm_le`) bounds the derivative in `ν` uniformly for `g` in a compact
  neighbourhood `C` of a point, so `‖H ν g - H ν₀ g‖ ≤ (4M/ρ) ‖ν - ν₀‖` there, and `H ν₀` is a
  uniform limit on `C` of continuous functions.

## The Haar measure and the domain integral

- `exists_isCovolumeOneAdeleHaar`: there is an additive Haar measure on `𝔸_K` for which `𝔸_K / K`
  has volume one. It is `μ₀(F)⁻¹ • μ₀` for any additive Haar measure `μ₀` and the fundamental
  domain `F = adeleCovolumeDomain K`. `μ₀(F)` is finite because `F` has compact closure, and nonzero
  because the translates of `F` by the countable group `K` cover `𝔸_K`.
- `borelWhittakerDomainIntegral l ψ μ Φ g` is
  `∫_{x ∈ D} Φ(l(x) g) ψ(-∑ᵢ x_{i,i+1}) dx`, where
  `D = patternAdeleDomain K fullUpperPattern fullUpperTransitive` is the fundamental domain of
  `N(K)` in `N(𝔸_K)` and the measure is `patternAdeleMeasure … μ`. By
  `borelWhittakerCoefficient_eq_patternIntegral` (module
  `Langlands.Covering.KazhdanPatterson.BorelWhittakerComparison`) it is the Whittaker coefficient
  `borelWhittakerCoefficient U ψ Φ g` when `Φ` is continuous and left invariant under `l(N(K))`
  and `l` is a continuous lift compatible with `U`. `borelWhittakerDomainIntegral_const_mul` takes
  scalars out of it.
- `differentiableOn_borelWhittakerDomainIntegral`: if `H ν g` is holomorphic in `ν` on an open set
  `W`, bounded on `W × C` for every compact `C`, and continuous in `g` for `ν` in a set whose
  intersection with `W` is dense in `W`, then `ν ↦ borelWhittakerDomainIntegral l ψ μ (H ν) g` is
  holomorphic on `W`. `D` lies in a compact set `C₀` (`patternAdeleDomain_subset_compact`), so the
  integrand is bounded by the bound of `H` on `W × (x ↦ l(x) g)(C₀)`, and `D` has measure one
  (`patternAdeleMeasure_domain`). The integrand is measurable for the `ν` with `H ν` continuous,
  and for the other `ν ∈ W` it is a pointwise limit of such integrands. The Library's
  `differentiableOn_integral_of_bounded` (module `Langlands.Analysis.SeveralComplex.ParametricIntegral`)
  gives the holomorphy.
- `exists_differentiableOn_borelWhittakerDomainIntegral`: if `Φ` is locally uniformly holomorphic
  at `ν₀` on a dense set `Dom` (`IsLocallyUniformHolomorphicAt`) with continuous members there,
  then on the interior `W` of the neighbourhood of the definition, `Φ` agrees on `W ∩ Dom` with the
  family `H`, and the domain integrals of `H` are holomorphic on `W`.

## The cover

`exists_continuous_compatibleBorelLift` gives a continuous homomorphism `L : N(𝔸_K) → E`,
compatible with the block lifts of `kpNumberFieldUnipotentLiftFamily` and equal to `σ` on `N(K)`:
the splitting `borelUnipotentSplitting`, which exists because the kernel of the projection is
central and killed by `n`, with the Library's continuity, compatibility and rationality results.

## The proof of the main theorem

Fix the data, `ψ` and `f ∈ 𝓕₀(ω)`. Take `L` as above, a Haar measure `μ` with
`𝔸_K / K` of volume one, and the five properties of `KPEisensteinUniformHolomorphyProperties`.
`U` is open and dense, by the meromorphy of `ν ↦ Eis ν f 1`. For `ν ∈ U`, `Eis ν f` is continuous
and invariant under `σ(GL_r(K))` (property 1), so its Whittaker coefficient at `1` is its domain
integral. The sets of points of `U` where the factors `Λ i j (1 + n(ν_i - ν_j))`, respectively
`Λ i j (n(ν_i - ν_j))`, are analytic are dense, as intersections of the dense open set `U` with
dense sets.

1. **Continuation.** By `isMeromorphicOn_iff` the meromorphy is checked with complex
   differentiability. Holomorphy on `U`: near `ν₀ ∈ U`, property 2 and
   `exists_differentiableOn_borelWhittakerDomainIntegral` give an open `W ∋ ν₀` on which the
   Whittaker coefficient agrees, on `W ∩ U`, with a holomorphic function. Local denominators:
   near any `s₀`, property 3 gives `d` analytic at `s₀`, not identically zero near `s₀`, and an
   open `W` on which `d(ν) · W(Eis ν f)` agrees on `W ∩ U` with the holomorphic domain integral of
   the extension. A ball about `s₀` inside `W` on which `d` is analytic is the required connected
   neighbourhood, and `d` does not vanish identically on it.
2. **The normalized coefficient.** Near `ν₀` in `Ω₊` off the `T_α`, property 4 gives the same
   conclusion for `∏_{i<j} Λ i j (1 + n(ν_i - ν_j)) · W(Eis ν f)` at the points of `U` where every
   factor is analytic.
3. **The residue.** Let `ω` be exceptional and `θ` a residue. Property 5 gives an open `W ∋ 0` and
   a family `H`, holomorphic in `ν`, locally bounded, with
   `(∏_{i<j} Λ i j (n(ν_i - ν_j)))⁻¹ · Eis ν f = H ν` on `W` at the points of the residue filter.
   That filter is nontrivial (`neBot_nhdsWithin_kpExceptionalResidueDomain`), so the residue limit
   of `IsKPExceptionalResidue` and the continuity of `H · g` at `0` give `θ f = H 0`. By
   `continuous_of_locallyUniform`, `H 0` is continuous, and it is invariant under `σ(GL_r(K))` as a
   limit of invariant functions. So `W(θ f)` is the domain integral of `H 0`. At the points `ν` of
   the filter of the statement near `0`,
   `(∏ Λ(n(ν_i - ν_j)))⁻¹ · (∏ Λ(1 + n(ν_i - ν_j)) · W(Eis ν f)) = ∏ Λ(1 + n(ν_i - ν_j)) · I(ν)`,
   where `I(ν)` is the domain integral of `H ν`. The first factor tends to `a` by `hlim`, and `I` is
   holomorphic, hence continuous, at `0`. So the product tends to `a · W(θ f)`. The first limit of
   the third assertion is `hlim` on a smaller set.

## The statement for the cover of Kazhdan and Patterson

`kpEisensteinWhittakerContinuationStatement_of_uniform` takes the data of
`KPEisensteinWhittakerContinuationStatement`, applies
`kpEisensteinWhittakerContinuationProperties_of_uniform` to the cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` with its rational splitting, using the uniform
properties given by `KPEisensteinUniformHolomorphyStatement` for the same data, and supplies `hlim`
by `kpWeil_tendsto_normalizingProduct`.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. §II.2, printed
pp. 120–121 (PDF pp. 87–88): `Ψ*`, `Ψ` and Theorem II.2.3 with its proof.
