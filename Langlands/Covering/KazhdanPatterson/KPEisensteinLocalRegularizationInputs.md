# Two inputs for the local regularization of the Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationInputs` states two
propositions about the continued Eisenstein series on the adelic covers of `GL_r(𝔸_K)`, in the
namespace `Langlands.KazhdanPatterson` (universes `u` for the number field and `w` for the
coefficient group). The file states them and does not prove them. The module
`Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationReduction` derives
`KPEisensteinLocalRegularizationStatement` from them and from
`Langlands.Covering.CentralCover.CoverUniformGrowthTaylorStatement`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  registered as `kazhdan-patterson-1984-metaplectic-forms`: §II.1, printed pp.107–109, for the
  particular cover constructed in §0.2: the map `G̃_𝔸 → G_𝔸` is a finite covering (p.107), and
  the Eisenstein series of smooth sections converges and continues meromorphically with values in
  the slowly increasing functions (pp.108–109). No uniform bound for all enveloping derivatives at
  one exponent is given there.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`:
  Theorem 2.3, journal p.191, and the Corollary at the end of §8.6, p.226, for the linear group
  `G(𝔸)` and `K`-finite inducing data: near every point `λ₀` there are `R > 0` and `k ≥ 0` such
  that `∏_β ⟨λ - λ₀, β^∨⟩^k E(φ, λ)` is holomorphic near `λ₀` with values in the Fréchet space of
  smooth functions of uniform moderate growth of exponent `R` (§7.1). On p.189 the extension to
  smooth, not `K`-finite, automorphic forms is explicitly left outside the paper. §3.1, p.192:
  meromorphic functions with values in a locally convex space.
- The page of `Langlands.Covering.CentralCoverEisensteinStatements` describes the framework of
  automorphic forms and Eisenstein series on finite central coverings, after Mœglin–Waldspurger,
  and the analogous statements made there.

## Common data

Both statements take the data of `KPEisensteinLocalRegularizationStatement` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction`): a number field
`K` with `CompactSpace (AdeleQuotient K)`, `n` with `NeZero n`, `r`, a finite commutative group
`A` of exponent dividing `n`, arbitrary cocycle data `D` on the tame adelic level, an integer `c`,
the local topologies with `hOpen` and `hπ`, a rational lift `σ` with `hσ`, a genuine character
`ε` of `A`, a character `ω` of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter` and a
real exponent `l` with `IsKPEisensteinExponent`. They also take a family
`Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ` (with `E = D.cocycle.Extension`) and an open set `U` with
the two defining properties of the continued series:

- for `ν` with `l + Re ν - ρ` in the open dominant Weyl chamber, that is
  `(lᵢ + Re νᵢ) - (lᵢ₊₁ + Re νᵢ₊₁) > 1` for consecutive coordinates
  (`IsKPEisensteinDominant (fun i => l i + (ν i).re)`; Kazhdan–Patterson p.109), every
  `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` and every flat family `F` through `f`
  (`IsFlatBorelFamily`), `Eis ν f = kpEisensteinSeries D σ (F ν)`;
- for every such `f` and every `g : E`, `ν ↦ Eis ν f g` is meromorphic with domain of holomorphy
  `U` (`IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) _ U`).

Every continuation with these properties is covered, not one chosen continuation.

## The statements

- `KPCoverFrechetContinuationStatement`: for every `f ∈ 𝓕₀(ω)`, every closed matrix embedding
  `rho` of `GL_r` of positive size `N` and every smooth atlas `hsmooth` with commutator datum
  `hcalc`, with the topology `D.adelicTopology` on the cover,
  `IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection D) (kpCoverRationalLift D σ)
  (fun ν => Eis ν f) (fun _ => True)`. By the definition in
  `Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`, this says: near every
  `ν₀ ∈ ℂʳ` there are an open set `W ∋ ν₀`, an exponent `R`, a subgroup `L` of finite level and a
  meromorphic function `F'` on `W` with values in
  `UniformGrowthFrechetSpace hsmooth hcalc rho (kpCoverProjection D) (kpCoverRationalLift D σ) hN
  hrho R L`, whose value at each point of its domain of holomorphy is `Eis ν f`.
- `KPEisensteinCenterCharacterStatement`: with the topology `D.adelicTopology`, every element `z`
  of the centre `ArchimedeanGL.EnvelopingCenter K r` of the archimedean enveloping algebra has an
  entire function `χ : ℂʳ → ℂ` such that for every `f ∈ 𝓕₀(ω)` and every `ν ∈ U`,
  `envelopingDerivative (kpNumberFieldAdelicProjection D) (ArchimedeanGL.centerInclusion K r z)
  (Eis ν f) = fun g => χ ν * Eis ν f g`.

## Mathematical origin

For the first statement, Bernstein–Lapid's Corollary at the end of §8.6 is the model: for the
linear group and `K`-finite inducing data, the denominator `∏_β ⟨ν - ν₀, β^∨⟩^k` makes the series
holomorphic near `ν₀` with values in one Fréchet space of exponent `R`. The proposition asks for
the analogous fixed-exponent continuation on the cover, measured with the matrix height of the
embedding `rho`, for all smooth finite-level sections and arbitrary cocycle data as specified
above. The subgroup `L` is an existential witness: a finite-level subgroup under which the local
Fréchet representative `F'` is right invariant; the proposition does not relate it to a level of
the section `f`. Kazhdan–Patterson §II.1 gives the
particular covering setup and the continuation into slowly increasing functions, which is weaker
than a fixed-exponent bound on all derivatives. Neither source proves the proposition in this
generality. In the module `Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationReduction`
it is a hypothesis.

The second is the infinitesimal character. The centre of the enveloping algebra acts on the
flat section `f_ν` through the Harish-Chandra homomorphism applied to the differential of the
inducing character twisted by `ν`, a polynomial in `ν`; the action commutes with the absolutely
convergent sum in the dominant chamber; and the identity extends to `U` by meromorphic
continuation.
