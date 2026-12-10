# DiscreteSeriesCoefficientOrbitalReductionStatement

Module `Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalReductionStatement`.
It states `Langlands.RealReductive.DiscreteSeriesCoefficientOrbitalReductionStatement R`
and does not prove it.

## Statement

For a linear real reductive group `R`, with the Borel measurable structure
on \(^{0}G\) (`R.zeroGroup`) of the module `OrbitalIntegral`, the statement
is the implication

\[
  \text{S6.7} \Longrightarrow \text{S6.1} \Longrightarrow \text{(I1)}
  \Longrightarrow \text{(I2)} \Longrightarrow \text{(I3)}
  \Longrightarrow \text{S13.3},
\]

whose terms are the following Library statements about `R`. Each of them
begins with the hypothesis `R.IsInnerType` and quantifies over all Haar
measures `μ` on \(^{0}G\); S6.7, (I1) and (I2) also quantify over all Iwasawa
coordinates `dI : R.IwasawaCoordinates`, which fix the spherical function
`Ξ = RealReductiveGroup.sphericalXi dI`. The Cartan length is
`σ = R.cartanLength`, and `ν_s(f) = sup |f| Ξ⁻¹ (1 + σ)^s` is the order-zero
seminorm on \(^{0}G\). At a regular `γ ∈ ⁰G`, an element of
`OrbitalMeasureData μ γ` is a choice of measures on the centralizer and on
the coset space `Z₀(γ)\⁰G` compatible with `μ`; the orbital integrals below
are taken for every such choice.

- S6.7, `DiscreteSeriesCoefficientDecayStatement R`: if `R` is of inner
  type, then for every `dI`, every Haar measure `μ`, every irreducible
  discrete series `π` (`IsDiscreteSeries R π μ`) on which \(A_G\) acts by
  the scalars `χ a` of a continuous character `χ`, all `K`-finite `x, y`
  and every `s ≥ 0`, the coefficient `g ↦ ⟪x, π(g) y⟫` on \(^{0}G\) has
  `ν_s < ∞`.
- S6.1, `DiscreteSeriesExistenceStatement R`: if `R` is of inner type, then
  for every Haar measure `μ`, its second part gives every irreducible
  discrete series with \(A_G\) acting by the scalars of a continuous
  character a Harish-Chandra module `(ρ, dπ)` on its Harish-Chandra space
  (`IsHarishChandraModuleOf`) with an infinitesimal character
  (`HasInfinitesimalCharacter dπ`).
- (I1), `RegularOrbitalWeightIntegrableStatement R`: if `R` is of inner
  type, then for every `dI`, every Haar measure `μ` and every regular
  `γ ∈ ⁰G` there is `r ≥ 0` such that, for every choice of orbital measures
  in `OrbitalMeasureData μ γ`, the orbit function of the weight
  `Ξ (1 + σ)^{-r}` is integrable on `Z₀(γ)\⁰G`.
- (I2), `EllipticOrbitalWeightStatement R`: if `R` is of inner type, then
  for every `dI` and every Haar measure `μ`, with `V` the elliptic regular
  set of \(^{0}G\): (i) for some `r ≥ 0` the conjugation integrals
  `y ↦ ∫ Ξ (1 + σ)^{-r}(x⁻¹ y x) dμ(x)` are finite on `V` and bounded on its
  compact subsets; (ii) for every continuous `f` on \(^{0}G\) with
  `ν_s(f) < ∞` for all `s ≥ 0`, the function `y ↦ ∫ f(x⁻¹ y x) dμ(x)` is
  continuous on `V`.
- (I3), `SquareIntegrableCoefficientSelbergStatement R`: if `R` is of inner
  type, then for every Haar measure `μ`, every Hilbert representation `π`
  whose action preserves the inner product on `K`, and every action `dπ`
  of \(\mathfrak{g}_{\mathbb{C}}\) on the Harish-Chandra space of `π` that
  agrees with the derivative of `π` on `1 ⊗ 𝔤`: if `x` is `K`-finite, `y`
  is a smooth `K`-finite vector (an element of the Harish-Chandra space)
  whose span under \(Z(\mathfrak{g}_{\mathbb{C}})\) is finite-dimensional,
  and the coefficient `g ↦ ⟪x, π(g) y⟫` lies in `L²(⁰G, μ)`, then its
  orbital integrals vanish at every regular nonelliptic `γ ∈ ⁰G`.
- S13.3, `DiscreteSeriesCoefficientOrbitalStatement R`: if `R` is of inner
  type, then for every Haar measure `μ`, every irreducible discrete series
  `π` on which \(A_G\) acts by the scalars `(χ a)⁻¹` and which has a central
  character `ω` (`HasCentralCharacter R (linearRepresentation π.action) ω`),
  and every `x` and `d` with `R.IsNormalizedInverseCoefficient π μ x d` (a
  unit `K`-finite vector `x` and its formal degree `d` relative to `μ`),
  the normalized inverse coefficient `b(g) = d ⟪x, π(g⁻¹) x⟫` satisfies:
  (a) at every regular `γ ∈ ⁰G` and for every choice of orbital measures in
  `OrbitalMeasureData μ γ`, the orbital integral of `b` converges
  absolutely; (b) on the elliptic regular set `V` the conjugation integrals
  `y ↦ ∫ b(x⁻¹ y⁻¹ x) dμ(x)` converge absolutely, the integrals of their
  absolute values are bounded on compact subsets of `V`, and they are
  continuous on `V`; (c) at every regular nonelliptic `γ` and for every
  choice of orbital measures, the orbital integral of `b` vanishes.

S6.1, S6.7 and S13.3 are items of the design note
`notes/representation/real-reductive-groups-design.md`. All statements with
a representation are taken at the same universe `w`.

## Origin

The implication is derived: it cuts the argument for S13.3 at its analytic
inputs, and does not appear in this form in a source. Fix `R` of inner type,
a Haar measure `μ`, Iwasawa coordinates `dI`, and `π`, `χ`, `x`, `d` as in
S13.3. The character `a ↦ χ(a)⁻¹` by which \(A_G\) acts on `π` is
continuous, because it is read off from the continuous orbit map of the
nonzero vector `x`; so S6.7 and S6.1 apply to `π`.

- Convergence at regular elements: since `π` is unitary on \(^{0}G\),
  `|b(g)| = d |⟪x, π(g) x⟫|`, and S6.7 bounds this by `C Ξ (1 + σ)^{-r}`
  for every `r`. (I1) gives the integrability of the orbit function of this
  weight for one `r`.
- Elliptic set: by unitarity on \(^{0}G\),
  `b(x⁻¹ y⁻¹ x) = conj b(x⁻¹ y x)`. The integrability and the bound on
  compact subsets follow from the bound on `|b|` and part (i) of (I2); the
  continuity follows from part (ii) of (I2) applied to `b`, which is
  continuous with finite seminorms `ν_s(b)` by S6.7.
- Vanishing at nonelliptic regular elements: on \(^{0}G\),
  `b = d · conj ⟪x, π(·) x⟫`, so the orbital integrals of `b` are `d` times
  the conjugates of those of the coefficient `⟪x, π(·) x⟫`. (I3) applies to
  this coefficient with the Harish-Chandra module `(ρ, dπ)` of S6.1: `π`
  preserves the inner product on `K` because `K ⊆ ⁰G` and `π` is unitary
  on \(^{0}G\); `dπ` agrees with the derivative of `π` on `1 ⊗ 𝔤` by the
  definition of a Harish-Chandra module; `x` lies in the Harish-Chandra
  space, since an irreducible representation that is unitary on \(^{0}G\)
  with scalar \(A_G\)-action is admissible and the Harish-Chandra space of
  an admissible representation is its space of `K`-finite vectors; `x` is
  \(Z(\mathfrak{g}_{\mathbb{C}})\)-finite, because `dπ` has an infinitesimal
  character; and the coefficient is square integrable on \(^{0}G\) because
  `π` is a discrete series.

The sources prove the corresponding facts in their own setting.
Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
works with connected reductive groups that are acceptable (§7, p. 15, and
§17, p. 32). His Theorem 5, p. 32, bounds the integral of
`Ξ (1 + σ)^{-r}` over the quotient of the group by the centre of a Cartan
subgroup, multiplied by `|Δ(a)|`, at regular Cartan parameters `a`, and
Theorem 6, p. 32, gives the convergence of that integral over the quotient
by the full centralizer at a semisimple element. Lemma 26, pp. 35–36,
estimates the normalized Cartan integral `F_f` on the regular part of a
Cartan subgroup and extends it continuously from smooth compactly supported
functions to the Schwartz space; Lemma 27, p. 37, identifies `F_f` with the
orbital integral up to sign and denominator factors. Theorem 11, p. 78,
states that a square-integrable function that is `K`-finite and finite
under the centre of the enveloping algebra lies in the Schwartz space, and
that its orbital integral at a semisimple nonelliptic element exists and
vanishes; it combines Corollary 3 of Lemma 64, p. 77 (the vanishing for
such functions in the Schwartz space) with Corollary 1 of Lemma 65, p. 77. The statement here uses instead the orbital integrals
on `Z₀(γ)\⁰G` of the module `OrbitalIntegral` and the conjugation integrals
over \(^{0}G\) on the elliptic regular set, without the normalizing factors
of `F_f`, and keeps the five inputs, stated at the Library's scope, as
hypotheses; it asserts only the implication. The page of
`DiscreteSeriesCoefficientOrbitalStatement` cites the same sources for
S13.3.
