# The normalized long intertwining operator of Kazhdan and Patterson factors locally at a finite place

The proposition
`Langlands.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationStatement` is the local
step in the argument of Kazhdan and Patterson for Theorem II.2.1 (§II.1, p. 114, and §II.2,
p. 118). Its subject is the normalized long intertwining operator

`Ĩ_{w₀}(f, ω) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} I_{w₀}(f, ω')`

at an exceptional quasicharacter `ω` (p. 114). At a finite place `v`, the Eisenstein section
space `𝓕₀(ω)` is spanned by the ranges of linear maps `T : V(P) → 𝓕₀(ω)` from the local
principal series that intertwine with right translation by the local cover. For each map in the
family, `Ĩ_{w₀}(T x) = 0` whenever the standard intertwining integral `I : V(P) → V(^{w₀}P)`
vanishes on `x`.

The proposition has the form of
`Langlands.KazhdanPatterson.KPExceptionalResidueLocalFactorizationStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationStatement`). There the
residue `θ` of the Eisenstein series appears in place of `Ĩ_{w₀}`. The module states the
proposition and does not prove it. The module
`Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationReduction` proves that
this proposition, `KPExceptionalGlobalKernelStatement` and `KPEisensteinContinuationStatement`
together imply `KPExceptionalResidueLocalFactorizationStatement`.

## Setting

The setting is that of `KPExceptionalResidueLocalFactorizationStatement`. It uses the number field
`K` with a primitive `n`-th root of unity (`hζ`) and the cover
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of `GL_r(𝔸_K)`, built from
the supplied Steinberg data. It also uses the rational lift `σ`, the topologies on the local
extensions with `hOpen` and `hπ`, and the injective character `ε : μ_n(K) →* ℂˣ`. At a finite place
`v`, `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` is the local cover. The
faithful character of `μ_n(K_v)` is `ε_v = kpFinitePlaceCoefficientCharacter hζ v ε hε`. The
inclusion of the extension of `σ_v` into the adelic cover is
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs`. The long intertwining
integral needs an additive measure `μA` on `𝔸_K`.

## The statement

`KPExceptionalLongResidueLocalFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε μA` has
the following hypotheses, in this order.

- A quasicharacter `ω` of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter`,
  `IsKPEisensteinExponent` (real exponent `l`) and `IsKPAdelicExceptionalCharacter`.
- Root characters `χ i j` with `IsKPRootPowerHeckeCharacter` and completed L-functions `Λ i j`
  for `i < j`.
- A function `Iw ν f g` and a set `U` of parameters with the defining properties of the continued
  long intertwining integral, exactly as in `KPExceptionalGlobalKernelProperties`. Let `ν` be a
  parameter with `l + Re ν` dominant (`IsKPEisensteinDominant`), and let `f ∈ 𝓕₀(ω)` with
  `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`. Let `F` be a flat family through `f`
  (`IsFlatBorelFamily`), and let `t` be the diagonal of an Iwasawa factorization of the image of
  `g` (`IsBorelIwasawaDiagonal`). Then
  `borelIntertwiningIntegral … μA Fin.revPerm (F ν) g = borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g`.
  For every `f ∈ 𝓕₀(ω)` and every `g`, the function `ν ↦ Iw ν f g` is meromorphic with domain
  of holomorphy `U` (`IsMeromorphicOn`).
- A limit `Ĩ` of `Iw` at `0` on `𝓕₀(ω)` normalized as the residues:
  `IsKPExceptionalResidue D 𝓕₀(ω) Λ Iw U Ĩ`. That is, for `f ∈ 𝓕₀(ω)` and every `g`, the product
  `(∏_{i<j} Λ i j (n(ν i − ν j)))⁻¹ · Iw ν f g` tends to `Ĩ f g` as `ν` tends to `0` through the
  points of `U` at which every `Λ i j` is analytic at `n(ν i − ν j)`.
- The local data of `KPExceptionalResidueLocalFactorizationProperties`. These are a finite place
  `v`, local splitting data `D_v` making `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a
  homeomorphism, and inducing data `P : KPPrincipalSeriesCharacter σ_v D_v ε_v` whose central
  character agrees with `ω` through `j_v`. The data also include a lift `g` of the permutation
  matrix of `w₀ = Fin.revPerm` and a Haar measure `μ` on `kpIntertwiningSubgroup σ_v D_v _ g`.
  The last item is an intertwining map `I` from the principal series of `P` to that of
  `P.weylTwist hg` with `HasKPIntertwiningIntegral _ P hg μ I`.

The conclusion is

`𝓕₀(ω) ≤ ⨆ T ∈ {T ∈ rightTranslationIntertwiners (P.principalSeries _).obj.representation j_v 𝓕₀(ω) | ∀ x, I x = 0 → Ĩ (T x) = 0}, LinearMap.range T`.

`KPExceptionalLongResidueLocalFactorizationStatement` asserts these properties for every `K`,
`n`, `hζ`, `r`, `c`, `hc`, `ρ`, `J`, `hJ`, `s`, `hs`, `hcoeff`, `hTor`, every choice of topologies
with `hOpen` and `hπ`, and every injective `ε`. The rational lift is
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` with its projection identity, as in
`KPExceptionalResidueLocalFactorizationStatement`. The measure is every additive Haar measure
`μA` on `𝔸_K` with `meas(𝔸_K / K) = 1` (`IsCovolumeOneAdeleHaar`), as in
`KPExceptionalGlobalKernelStatement`.

The hypotheses on `Iw`, `U` and `Ĩ` are those of `KPExceptionalGlobalKernelProperties` with the
hypotheses on the Eisenstein series removed. The last condition in `IsMeromorphicOn` writes
`Iw ν f g` near every point as a quotient `h / g` of holomorphic functions on a connected
neighbourhood, with `g` not identically zero. By the identity theorem, `ν ↦ Iw ν f g` on the dense
open set `U` is therefore determined by its values on the nonempty open dominant region, where the
first hypothesis fixes it. So every `Iw` with these properties is the continuation of the long
intertwining integral `I_{w₀}`, and every such `Ĩ` is its normalized value at `0`.

## Derivation from the source

The argument is the one described on the page of `KPExceptionalResidueLocalFactorizationStatement`,
up to the step that produces `Ĩ_{w₀}(T_y x) = 0`. Use the second inducing realization of `𝓕₀(ω)`
in §II.1, pp. 108–109. A section of finite level is expanded at `v` in a basis of the
finite-dimensional space of scalar sections at `v` fixed by a compact open subgroup. The finiteness
comes from the finite index of the scalar inducing torus (§0.3, pp. 55–56, and the proof of
Lemma I.1.3, p. 60). The coefficients are sections `y` away from `v`, and the maps
`T_y(x) = x ⊗ y` are equivariant at `v`. Their ranges span `𝓕₀(ω)`.

In the chamber of absolute convergence the long integral over the adelic unipotent group is the
product of the integral at `v` and the integral over the remaining places. This is the
factorization of Proposition II.1.2 (p. 110), by Fubini. Continuation and the normalized limit of
p. 114 give `Ĩ_{w₀}(T_y x) = I x ⊗ Ĩ^v y` up to a nonzero scalar, which comes from the choice of
local operator. Here the normalized factor `Ĩ^v` away from `v` is continued by dividing by the
value of the local integral at a test section where it is nonzero near the exceptional point.
Hence `I x = 0` gives `Ĩ_{w₀}(T_y x) = 0`.

## Comparison with the sources

- Kazhdan and Patterson normalize by `L((ω')_α^n)`, while `IsKPExceptionalResidue` uses the
  completed L-functions `Λ i j` in Tate's normalization. The two differ by the nonzero constant
  `π^{r₂}` for each positive root, where `r₂` is the number of complex places of `K`. This is
  explained on the page of `KPExceptionalResidueStatement`. The display on p. 114 also omits an
  epsilon-factor scalar, which is nonzero. Neither constant changes the condition `Ĩ (T x) = 0`.
- The inducing data `P`, the lift `g`, the measure `μ` and the operator `I` are those of
  `KPExceptionalResidueLocalFactorizationProperties`. The comparison of `V(P)` with the local
  component `V(ω_v)` of the source is described on the pages of that statement and of
  `KPThetaFiniteComponentStatement`.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. The retained source is `kazhdan-patterson-1984-metaplectic-forms`,
  SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  Subtract 33 from printed page numbers for the PDF pages. Section II.1 has the two inducing
  realizations on pp. 108–109 and the long integral and its factorization in Proposition II.1.2
  on p. 110. The normalized operator `Ĩ_{w₀}` and its factorization over the places are on
  p. 114 (PDF p. 81). Theorem II.2.1 and its proof are on p. 118 (PDF p. 85). The finite torus
  quotient and scalar compact restrictions use §0.3, pp. 55–56, and §I.1, pp. 58–60.
  [Published article](https://pmihes.centre-mersenne.org/articles/10.1007/BF02698770/)
- The proposition is derived: it isolates the step of the argument on p. 118 that concerns
  `Ĩ_{w₀}` alone. The source does not state it separately.
