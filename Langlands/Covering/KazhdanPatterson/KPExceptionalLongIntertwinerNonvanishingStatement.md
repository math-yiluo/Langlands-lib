# Nonvanishing of the normalized long intertwining operator at an exceptional point

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingStatement`
states that the normalized long intertwining operator of Kazhdan and Patterson does not vanish at
an exceptional point. It concerns the number field cover of `GL_r(𝔸_K)` built from their Hilbert
symbol. Let `ω` be exceptional and let `𝓕₀(ω)` be the space of sections, as in
`Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement`. Kazhdan and Patterson
(§II.1, p. 114) define

`Ĩ_{w₀}(f₀, ω) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} I_{w₀}(f₀, ω')`.

The statement asserts that `Ĩ_{w₀}(f₀, ω) ≠ 0` for some `f₀ ∈ 𝓕₀(ω)`. It is the proposition
`Langlands.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingStatement`. The module states
it and does not prove it.

The constant term of the residue `θ(·, f₀)` of the Eisenstein series at `ω` is `Ĩ_{w₀}(f₀, ω)`,
and `θ(·, f₀) = 0` exactly when `Ĩ_{w₀}(f₀, ω) = 0` (`KPExceptionalGlobalKernelStatement`). So the
statement is the input that makes the residue nonzero. The module
`Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingReduction` proves that
`KPExceptionalResidueNonvanishingStatement` follows from this statement,
`KPExceptionalGlobalKernelStatement` and `KPEisensteinContinuationStatement`.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement`,
whose page describes it in detail. `K` is a number field and `n` a positive integer, with a
primitive `n`-th root of unity in `K` (`hζ`), `r` a natural number and `c` an integer. The cover
is `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, an extension of
`GL_r(𝔸_K)` by `μ_n(K) = rootsOfUnity n K`, and
`σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` lifts
`GL_r(K)` to the cover over the rational embedding. The local extensions carry topologies making
them topological groups, with the lifted levels open at almost all places (`hOpen`) and the
projections local homeomorphisms (`hπ`). `ε : μ_n(K) →* ℂˣ` is an injective character and `μ` an
additive Haar measure on `𝔸_K` with `IsCovolumeOneAdeleHaar μ` (`meas(𝔸_K / K) = 1`), which
normalizes the intertwining integrals.

The proposition `KPExceptionalLongIntertwinerNonvanishingProperties D c hOpen hπ hA σ hσ ε μ`
formulates the assertion for any restricted-product cocycle data `D` with coefficients killed by
`n` (`hA`), any integer `c`, any lift `σ` of the rational points over the rational embedding
(`hσ`) and any measure `μ`. The statement asserts it for the cover above, with the same `c`, its
rational lift, the proof that `n`-th roots of unity are killed by `n` as `hA`, every injective `ε`
and every `μ` with `IsCovolumeOneAdeleHaar μ`. Unlike `KPExceptionalGlobalKernelStatement`, it
involves no constant term and has no premise `CompactSpace (AdeleQuotient K)`.

The declarations used are those of `KPExceptionalGlobalKernelStatement` other than
`kpEisensteinSeries` and `borelConstantTerm`: `kpPowerCenterPreimage`, `IsKPEisensteinCharacter`,
`IsKPEisensteinExponent`, `IsKPAdelicExceptionalCharacter`, `IsKPRootPowerHeckeCharacter`,
`HeckeCharacter.IsCompletedLFunction`, `kpEisensteinSections`, `IsKPEisensteinDominant`,
`IsFlatBorelFamily`, `IsBorelIwasawaDiagonal`, `borelHeightCharacter`,
`borelIntertwiningIntegral`, `kpNumberFieldUnipotentLiftFamily`, `IsMeromorphicOn` and
`IsKPExceptionalResidue`. `Fin.revPerm` is the longest permutation `w₀ : i ↦ r - 1 - i`; it is its
own inverse, so `(w₀ν)_i = ν (Fin.rev i)`.

## The statement

`KPExceptionalLongIntertwinerNonvanishingProperties` says: let `ω` be a quasicharacter of
`kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`, with a real exponent `l`,
and exceptional (`IsKPAdelicExceptionalCharacter D c ω`). Let `χ i j` (for `i < j`) be Hecke
characters with `IsKPRootPowerHeckeCharacter D c ω i j (χ i j)`, and `Λ i j` functions with
`(χ i j).IsCompletedLFunction (Λ i j)`. Let `Iw : ℂʳ → (cover → ℂ) → cover → ℂ` and `U ⊆ ℂʳ`
satisfy

- (*convergent range*) for `ν` with `IsKPEisensteinDominant (l + Re ν)`, `f ∈ 𝓕₀(ω)`, `F` the flat
  family through `f`, every `g` and every `t` with
  `IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t`,

  `borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w₀ (F ν) g = borelHeightCharacter (w₀ν) t · Iw ν f g`;
- (*meromorphy*) for `f ∈ 𝓕₀(ω)` and every `g`, `ν ↦ Iw ν f g` is meromorphic with domain of
  holomorphy `U`.

Then for every `Ĩ` with `IsKPExceptionalResidue D 𝓕₀(ω) Λ Iw U Ĩ` there is an `f ∈ 𝓕₀(ω)` with
`Ĩ f ≠ 0`, that is, `Ĩ f g ≠ 0` for some `g`. The residue condition says that for every
`f ∈ 𝓕₀(ω)` and `g`, `(∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹ · Iw ν f g → Ĩ f g` as `ν → 0` through the
points of `U` at which every `Λ i j` is analytic at `n(ν i - ν j)`.

## Reading of the statement

- **The operator.** The hypotheses on `Iw` and `U` are those of `KPExceptionalGlobalKernelStatement`
  for its `Iw`: `Iw ν f` is the continued long intertwining integral `I_{w₀} f_ν` of the flat
  family divided by the height character of `w₀ν`, the function `Mw w₀ ω ν f` of
  `KPEisensteinContinuationProperties`. As explained on the page of
  `KPExceptionalGlobalKernelStatement`, the limit `Ĩ f g` is `Ĩ_{w₀}(f, ω)(g)` of Kazhdan and
  Patterson, up to the nonzero constant `π^{-r₂ r(r-1)/2}` coming from the normalization of the
  completed L-functions (`r₂` is the number of complex places of `K`). The constant does not affect
  the assertion.
- **Existence of `Ĩ`.** The statement quantifies over all `Ĩ` with the residue property. Such an
  `Ĩ` exists by the first assertion of `KPExceptionalGlobalKernelStatement`. If none existed, the
  statement would hold vacuously for that `Iw`.
- **Which `Iw`.** The statement holds for all `Iw` and `U` with the listed properties. Such
  functions exist by `KPEisensteinContinuationStatement` (with `Iw = Mw w₀ ω`), and on `U` they are
  unique by the identity theorem, as explained on the page of `KPEisensteinHolomorphyStatement`.

## Comparison with the sources

Kazhdan and Patterson do not state the nonvanishing of `Ĩ_{w₀}` separately. On p. 114 they
factor `Ĩ_{w₀}` as a product of local operators, and on p. 118 they identify the representation
`π_θ` on the space `V_θ` of residues with the restricted tensor product of the local images
`V_0(ω_v)` of the local operators `I_{w₀,v}` (Theorem II.2.1). Each `V_0(ω_v)` is nonzero, so this
identification contains the nonvanishing. The printed factorization on p. 114 is off by a nonzero
scalar, as explained on the page of `KPExceptionalGlobalKernelStatement`; the scalar does not
affect the nonvanishing. The theorem in the source holds over any global field containing the
`n`-th roots of unity; the statement treats number fields only.

## The expected proof

1. **Factorization.** As in step 1 of the expected proof on the page of
   `KPExceptionalGlobalKernelStatement`, write `N_{w₀}` for the restricted tensor product of the
   locally normalized local operators
   `∏_{α>0} L_v(‖·‖ω_{α,v}^n) L_v(ω_{α,v}^n)^{-1} · I_{w₀,v}`. By the last display on p. 110 of
   Kazhdan and Patterson, at the exceptional point and in the second realization,
   `Ĩ_{w₀}(f, ω) = ∏_{i<j} Z_K(1 + j − i)^{-1} · N_{w₀}(f)`, with `Z_K(s) = L(‖·‖^s)` the completed
   Dedekind zeta function of `K`. Each `Z_K(1 + j − i)` with `j − i ≥ 1` is finite and nonzero.
2. **A test section.** Let `S` be a finite set of places containing the archimedean places, the
   places dividing `n` and the places where `ω` or the cover is ramified. Take `f` a pure tensor
   `⊗_v f_v` in the second realization, with `f_v` the normalized spherical vector for `v ∉ S` and,
   for `v ∈ S`, any `f_v` with `I_{w₀,v} f_v ≠ 0`.
3. **Local nonvanishing.** At the exceptional point `ω_{α,v}^n = ‖·‖_v^{j−i}` for `α = (i, j)`,
   which lies in the range of absolute convergence of the local integrals. There the local
   normalizing factors are finite and nonzero, so `N_{w₀,v} f_v ≠ 0` exactly when
   `I_{w₀,v} f_v ≠ 0`. For `v ∉ S`, the unramified computation of Proposition I.2.4 (the
   Gindikin–Karpelevich formula for the cover) shows that the normalized operator maps the
   spherical vector to the spherical vector of the target. For `v ∈ S`, a vector with
   `I_{w₀,v} f_v ≠ 0` exists by evaluating the integral at the identity on a section supported
   near the identity of the big cell. At a nonarchimedean place, the module
   `Langlands.Covering.KazhdanPatterson.KPIntertwinerNonvanishing` proves this for the local
   covers (`HasKPIntertwiningIntegral.ne_zero`). The archimedean places need the analogous
   argument for smooth sections.
4. **Conclusion.** `N_{w₀}(f) = ⊗_v N_{w₀,v} f_v` is a pure tensor with nonzero factors, so it is
   nonzero, and `Ĩ_{w₀}(f, ω) ≠ 0`.

This needs the factorization of the global intertwining integral into local integrals in the
second realization, with the unramified computation, and the local nonvanishing at the places of
`S`, including the archimedean places.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. §I.2: Proposition I.2.4, the unramified computation of the local intertwining
  operators. §II.1, printed p. 110 (PDF p. 77): the last display, the operator `I*_w` as the global
  Euler quotient times the tensor product of locally normalized local operators. Printed p. 113
  (PDF p. 80): exceptional `ω` and the residue `θ(g, f₀)`. Printed p. 114 (PDF p. 81): the
  definition of `Ĩ_{w₀}` and its factorization through `Z_k(s) = L(‖·‖^s)` and local operators.
  §II.2, printed p. 118 (PDF p. 85): `V_θ`, `π_θ` and Theorem II.2.1.
