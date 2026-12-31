# Arthur's identity (2.3.16) for split `Sp_{2n}` and `SO_{2n+1}`, with the archimedean operators

Module `Langlands.Global.SplitBCGlobalNormalizationIdentityStatement`, namespace
`Langlands.Global.ClassicalMatrixModel`.

## Mathematical content

Let `K` be a number field, `G = splitBC K b n` the split group `Sp_{2n}` (`b = .sp`) or
`SO_{2n+1}` (`b = .oddSO`) over `K`, `c` cuts of `n` with widths `n_k` and standard Levi
subgroup `M ≅ GL_{n_1} × ⋯ × GL_{n_r} × G_-`, `G_- = splitBC K b (n - c.last)`, and `P`, `P'`
the block parabolics of two chamber weights `e`, `e'` of `c`, with common Levi `M`. Let `u` be
a finite place of `K` and `π̇ = Π̇_1 ⊗ ⋯ ⊗ Π̇_r ⊗ π̇_-` an automorphic representation of
`M(𝔸_K)`, with `Π̇_k` cuspidal and `π̇_-` discrete, unramified at the finite places `v ≠ u`.

In the proof of Proposition 2.3.1 of J. Arthur, *The endoscopic classification of
representations: orthogonal and symplectic groups* (AMS Colloquium Publications 61, 2013,
§2.3, pp. 85–86), the global intertwining operator is the product
`M_{P'|P}(π̇_λ) = r_{P'|P}(π̇_λ) ⊗_v R_{P'|P}(π̇_{v,λ})` ((2.3.13)–(2.3.14)), with global
normalizing factor `r_{P'|P}(π̇_λ) = ∏_v r_{P'|P}(π̇_{v,λ})`, the local factors being Arthur's
canonical normalizing factors of the localizations `φ̇_v` of the generic global parameter. Two of
the identities that Arthur combines are

- (2.3.16) for `P'' = P`: `r_{P|P'}(π̇_λ) r_{P'|P}(π̇_λ) = 1`, from the functional equations of
  the Rankin–Selberg and symmetric or exterior square `L`-functions;
- (2.3.15) at the archimedean places: `R_{P|P'}(π̇_{v,λ}) R_{P'|P}(π̇_{v,λ}) = 1`
  ([A7, Theorem 2.1(R2)]).

Together they say that the archimedean operators `J_∞`, `J'_∞` in the two directions satisfy
`J'_∞ J_∞ = r_∞ r'_∞` on `π̇_∞`, and that this scalar is the inverse of the product of the local
normalizing factors at all finite places. This module states the two together, without proof, in
the form used at the place `u`: the archimedean operators, expanded as in the module
`Langlands.Global.SplitBCArchimedeanExpansionStatement`, multiplied by the meromorphic
continuations of the partial Euler products over the finite places `v ≠ u` (module
`Langlands.Global.SplitBCPartialNormalizationStatement`) and by the two local normalizing
factors at `u`, act on the automorphic form `φ` as the identity.

## Definitions

- `IsComponentLeviParameter F b c cGL τ ρ X`, over a `p`-adic field `F`, for representations
  `τ k` of the blocks `GL_{n_k}(F)`, `L`-parameters `ρ l` of degree `N l` and a family `X` of
  weight spaces of the standard representation of the dual group (parameters in matrix form over
  the model `ClassicalReflection.Tower.base F` of `W_F`, as in `ArthurNormalization.BlockPairs`):
  1. for each block `k` and each coordinate `i` of `k` (`c.start k ≤ i < k`), the weight space
     `X (e_i)` is an `L`-parameter `φ` of dimension `n_k` with
     `IsGLParameterOf F cGL (c.widthPNat k) … φ (τ k)` (the correspondence `cGL` attaches `φ` to
     `τ k`, through `Correspondence.baseWeilEquiv F : W_F ≃ Tower.base F`), and `X (-e_i)` has
     the class (`lClassOf`) of the dual `dualL φ`; the weights `±e_i` are written
     `restrict (BC.level b c) (±axis i)`;
  2. the zero weight space `X 0 = ⟨d₀, φ₀⟩` is equivalent to `⊕_l ρ l`: for a bijection
     `eσ : (Σ l, Fin (N l)) ≃ Fin d₀` and a matrix `A ∈ GL_{d₀}(ℂ)`, every value
     `A φ₀(t) A⁻¹` is the block diagonal matrix with blocks `ρ l (t)`, reindexed by `eσ`.

  For `τ k` the components at `u` of the `Π̇_k` twisted by `λ` and `ρ l` the parameters of the
  components at `u` of the cuspidal representations of a generic global parameter of `π̇_-`, the
  parameter `X` is the localization `φ̇_{u,λ}` of the generic parameter of `π̇_λ` at `u`, in
  the form in which `BlockPairs` and the normalizing factors of the module
  `Langlands.Global.SplitBCUnramifiedNormalizationStatement` take it.
- `placeBlockCharacter he u eF λ k g ∈ ℂˣ`, for `λ ∈ X^*(P) ⊗ ℂ`, a finite place `u` with an
  identification `eF : F ≃ K_u` and `g ∈ GL_{n_k}(F)`: the value of `ι(a)^λ`
  (`parameterCharacter`) at the point `a = chamberLeviPoint he (k ↦ g at u, 1)` of `M(𝔸_K)`
  whose block `k` is `g` placed at `u` (`GeneralLinearCuspidalData.placeInclusion`) and whose
  other components are `1`. It is the character of `GL_{n_k}(F)` by which the component at `u`
  of `Π̇_k` is twisted in `π̇_λ`; it is computed from the same character `parameterCharacter`
  as the twist `twistedSatakeParameter` at the places `v ≠ u`.

## Statement `SplitBCGlobalNormalizationIdentityStatement`

Hypotheses:

- the setting of `SplitBCArchimedeanExpansionStatement`: `K`, `b`, `n`, `c`, `e`, `e'`, the
  parabolic root presentations `r`, `r'` with split tori and the structural hypotheses on `G`,
  `P`, `M`, `N_P`, `N_{P'}`; a maximal compact subgroup `𝒦` with `hK`, `hK'`; `rho`, `hsmooth`,
  `hcalc`; cuspidal data `D`, irreducible summands `Pi k = Π̇_k` of the cuspidal spectra of the
  `GL_{n_k}`; torus data `(T, i, hi, I, eT, hc)` of `G_-` and an irreducible closed invariant
  nonzero subspace `Pm` of `L²` of `G_-`; `φ` automorphic on `N_P(𝔸) M(K) \ G(𝔸)` and induced
  from `(⊗_k Pi k) ⊗ Pm` (`IsInducedFromSlices`);
- the data of `SplitBCPartialNormalizationStatement` at the places `v ≠ u`: a finite place `u`,
  a generic global parameter `Pc` of `Pm` away from `u` (`IsGenericGlobalParameter`), Satake
  parameters `s`, `tm` of the `Pi k` and of `Pm` at the finite places `v ≠ u`
  (`IsUnramifiedLeviDatum`), uniformizers `ϖ v`, the components `ψ v` of the standard character
  of `𝔸_K / K` (`CuspidalWhittaker.localCharacter`) with self-dual measures `μF v`, conventions
  `C v` with `Correspondence.IsBaseCharacter … (ψ v) (C v).ψ`, block labels `wt`, and pairs
  `pair v λ` that are block pairs (`ArthurNormalization.BlockPairs`) of the unramified Levi
  parameter of the twisted Satake parameter (`twistedSatakeParameter`);
- the data at `u`: a `p`-adic field `F` with a ring isomorphism `eF : F ≃ K_u` continuous in both
  directions, the character `ψ_u` of `F` with `ψ_u = localCharacter K u ∘ eF`, a self-dual measure
  `μF_u`, conventions `C_u` with `IsBaseCharacter F ψ_u C_u.ψ`, and a full correspondence `cGL`
  for the `GL_m(F)` (`Correspondence.IsFullCorrespondence`); irreducible admissible
  representations `σ k` of `GL_{n_k}(F)` and `σ' l` of `GL_{N_l}(F)` with nonzero maps `Tk k`,
  `T' l` into `Pi k` and `Pc l` that intertwine them with the action of `GL(F) ≅ GL(K_u)` at `u`
  (components at `u` of the `Π̇_k` and of the `Pc l`); `L`-parameters `ρ' l` of the `σ' l`
  (`IsGLParameterOf`, quantified over proofs of `0 < Nc l`, supplied for every
  `l` by `IsGenericGlobalParameter`), the twists `σt λ k = placeBlockCharacter he u eF λ k · σ k`, parameters
  `X λ` with `IsComponentLeviParameter F b c cGL (σt λ) ρ' (X λ)`; and pairs `pair_u λ` that are
  block pairs of `X λ`, with `cont_u` their continuity;
- Borel measures `mu_fin`, `mu_fin'` on the quotients `(N_P ∩ N_{P'}) \ N_{P'}` and
  `(N_{P'} ∩ N_P) \ N_P` of the finite places other than `u`, pinned (`IsPinnedAwayMeasure`:
  right invariant, finite on compacts, with the product of the local volumes of the integral
  points for `μF v`), and Borel measures `mu_inf`, `mu_inf'` on the archimedean quotients such
  that, with Arthur's measures at `u` (`splitBCArthurMeasure F b n μF_u` for the local chamber
  parabolics of the labels `-e`, `-e'`), they are Fubini compatible with the global measures
  (`IsFubiniCompatible`, module `Langlands.Global.SplitBCPlaceIntertwining`), in both directions;
- expansions of the archimedean operators, as in the conclusion of
  `SplitBCArchimedeanExpansionStatement` for `mu_inf`, `mu_inf'`: functions `ξ j`, `χ l` on
  `G(𝔸_K)`, coefficients `coeff j` and `coeff' j l` meromorphic with domains `Dc`, `Dc'`
  (`IsMeromorphicInCoordinatesOn`), an `R` with
  `archimedeanIntertwining he he' hK hK' mu_inf φ λ x = finiteHeightFactor he he' hK hK' λ x · ∑_j coeff j λ · ξ j x`
  for all `x` and all `λ` with `r.IsRegularParameter hA hT R λ`, and for every `j` an `R` with
  `IsArchimedeanIntegrable hK' mu_inf' (ξ j) μ x` and
  `archimedeanIntertwining he' he hK' hK mu_inf' (ξ j) μ x = finiteHeightFactor he' he hK' hK μ x · ∑_l coeff' j l μ · χ l x`
  for all `x` and all `μ` with `r'.IsRegularParameter hA' hT' R μ`;
- functions `f`, `f'` on `X^*(P) ⊗ ℂ`, meromorphic with domains `Df`, `Df'`, and an `R` such
  that `f λ` is the product (`HasProd`) over the finite places `v ≠ u` of
  `chamberNormalizingFactor (CompletionPadic.padicField v) (C v) he' he wt (pair v λ) (cont v λ)`
  for every `λ` with `r.IsRegularParameter hA hT R λ`, and `f' λ` the product of the factors
  `chamberNormalizingFactor … he he' wt (pair v λ) (cont v λ)` for every `λ` whose transport
  `λ'` satisfies `r'.IsRegularParameter hA' hT' R λ'`.

Conclusion: there is a set `D₀ ⊆ X^*(P) ⊗ ℂ`, open and dense in linear coordinates
(`IsOpenDenseInCoordinates`, module `Langlands.Analysis.Meromorphic.CoordinateGluing`), such that
for every `λ ∈ D₀` and every `x ∈ G(𝔸_K)`

`chamberNormalizingFactor F C_u he he' wt (pair_u λ) (cont_u λ) · chamberNormalizingFactor F C_u he' he wt (pair_u λ) (cont_u λ) · f λ · f' λ · ∑_j coeff j λ · ∑_l coeff' j l λ' · χ l x = φ x`,

where `λ' = weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') λ` is the
transport of `λ` to `X^*(P') ⊗ ℂ` through `M`. The set `D₀` does not depend on `x`.

## How the statement renders (2.3.16) and (2.3.15)

- **The archimedean composite.** For `λ` regular for `P` and `μ` regular for `P'`, the operator
  `J'_∞(μ)` applied to `J_∞(λ)φ` is
  `finiteHeightFactor he he' hK hK' λ x · finiteHeightFactor he' he hK' hK μ x · ∑_j coeff j λ ∑_l coeff' j l μ · χ l x`:
  the archimedean integral leaves the finite component `x_f` unchanged, so the height factor of
  the first expansion passes through it, and the absolute convergence of the integrals of the
  `ξ j` (`IsArchimedeanIntegrable`) makes it linear on the sum. For distinct chambers
  the sufficiently deep regions do not meet on `μ = λ'`. For coincident parabolics
  the regions can coincide. The meromorphic continuation in `(λ, μ)` includes
  **both** finite height factors multiplying the double sum. On `μ = λ'` they cancel
  in the product `m_P(x_f)^λ m_{P'}(x_f)^{-λ'} · m_{P'}(x_f)^{λ'} m_P(x_f)^{-λ}`,
  since the transport back of `λ'` is `λ`. The double sum is thus `J'_∞(λ') J_∞(λ) φ`, which is
  `r_∞(λ) r'_∞(λ) φ` by (2.3.15) at the archimedean places.
- **Measures and characters.** Arthur's local factors use, at every place, the components of one
  character `ψ` of `𝔸_K / K` and the measures self-dual for them; their product gives
  `K \ 𝔸_K` the volume `1` ([T1, (3.3)], quoted by Arthur on p. 85). In the statement the
  characters at the finite places are the components `ψ v`, `ψ_u` of the standard character, the
  measures at the finite places are fixed by `IsPinnedAwayMeasure` and by Arthur's measures at
  `u`, and the archimedean measures `mu_inf`, `mu_inf'` are then determined by Fubini
  compatibility with the global measures: they are the products of the self-dual archimedean
  measures, for which (2.3.15) holds with the archimedean components of `ψ`.
- **Geometric parameters.** As in `SplitBCPartialNormalizationStatement`,
  `unramifiedLeviParameter` uses geometric Frobenius. For `f` the order
  `he' he` selects the weights opposite to the desired ones, then
  `artinFactorPair` dualizes their geometric pairs. Thus for the upper
  Borel of `Sp₂` at `z = q_v^{-s}` the forward Euler quotient is
  `(1 - q_v^{-1} z)/(1 - z)`. The opposite order gives the reverse
  quotient. Only the forward quotient tends to one deep in the forward
  chamber, so the choice matters before analytic continuation.
- **(2.3.16).** The meromorphic functions `f`, `f'` are the continuations of the products of the
  local normalizing factors over the finite places `v ≠ u`; together with the factors at `u` and
  at the archimedean places they make up `r_{P'|P}(π̇_λ)` and `r_{P|P'}(π̇_λ)`, whose product is
  `1` by (2.3.16). Multiplying the double sum `r_∞ r'_∞ φ` by the remaining factors gives `φ`.
- **The parameter at `u`.** The parameter `φ̇_{u,λ}` is assembled by
  `IsComponentLeviParameter` from the parameters of the
  twisted components `σt λ k` of the `Π̇_k` and the parameters `ρ' l` of the components of the
  generic global parameter `Pc`. Here `IsGLParameterOf` uses `GLNormalization.onLClasses`
  with the geometric `localWDClass`. Again `artinFactorPair` takes a dual.
  Opposite restricted weights of the dual Lie algebra have contragredient
  actions, including the Deligne factor. The signed GL blocks are dual and
  the residual parameter is self-dual by the classification and multiplicity
  one argument below. Thus the two raw chamber orders give the canonical
  factors in exchanged order. Both occur at the same `λ`, so their product
  is unchanged. The statement uses no local identification of `π̇_-` at `u`.
- **The archimedean parameter.** The archimedean factors `r_∞` are those of the archimedean
  components of the `Π̇_k` and of the generic global parameter `Pc`, and (2.3.15) applies to
  `π̇_∞` when `π̇_{-,∞}` lies in the archimedean packet of that parameter. The statement assumes
  matching of `Pm` with `Pc` only at the finite places `v ≠ u`; the archimedean matching follows
  from the global classification for the group `G_-` of lower degree (Arthur's Theorem 1.5.2;
  on p. 86 Arthur assumes that the global theorems hold for the global group of `π̇_-`) together
  with strong multiplicity one for isobaric representations of `GL_N`
  (Jacquet–Shalika): the parameter of `Pm` has the Satake parameters of `⊞_l Pc l` at almost all
  places, so it is the generic parameter `⊞_l Pc l`, and the archimedean components of `Pm` lie in
  its archimedean packets.
- **Open dense set.** `D₀` is chosen before `x`: the coefficients `coeff j`, `coeff' j l` and
  the factors `f`, `f'` do not depend on `x`, and `D₀` avoids their poles and those of the
  normalizing factors.

## Sources

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 85–86: the factorization
  (2.3.13)–(2.3.14) of the global intertwining operator and its global normalizing factor; the
  product formula (2.3.15) at the archimedean places, attributed to [A7, Theorem 2.1(R2)] and
  [A7, Appendix, Proposition 3.1] (J. Arthur, *Intertwining operators and residues I. Weighted
  characters*, J. Funct. Anal. 84 (1989)); the identity (2.3.16) and its proof from the functional
  equations; and the conclusion on p. 86: "Consider the product expression for the operator
  `M_{P'|P}(π̇_λ)` given by (2.3.13) and (2.3.14). We need only combine the multiplicative
  property (2.3.12) of this operator with its analogues (2.3.16) and (2.3.15) for the scalar
  factor in (2.3.13) and the factors with `v ≠ u` in (2.3.14)."
- H. Jacquet and J. Shalika, *On Euler products and the classification of automorphic forms II*,
  Amer. J. Math. 103 (1981): strong multiplicity one for isobaric representations.
