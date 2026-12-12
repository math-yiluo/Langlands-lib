# From tempered regular orbital integrals to the weight estimate

Module `Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableReductionStatement`.
It states `Langlands.RealReductive.RegularOrbitalWeightIntegrableReductionStatement` and does
not prove it.

## Statement

For a real reductive group `R`,
`RegularOrbitalWeightIntegrableReductionStatement R` is the implication

`RegularOrbitalIntegralTemperedStatement R → RegularOrbitalWeightIntegrableStatement R`.

- The premise (module `RegularOrbitalIntegralTemperedStatement`): for `R` of inner type, at
  every regular `γ ∈ ⁰G` the lower orbital integral `∫⁻ f(x⁻¹ γ x) dẋ` over `Z₀(γ)\⁰G` of a
  nonnegative compactly supported Schwartz function `f` is at most `C` times a finite sum of
  the seminorms `sup |D_i f| Ξ⁻¹ (1 + σ)^{s i}`, the words `D_i` and the exponents `s i` being
  chosen before the orbital measures.
- The conclusion (module `RegularOrbitalWeightIntegrableStatement`): for `R` of inner type, at
  every regular `γ ∈ ⁰G` there is `r ≥ 0` such that for every choice of orbital measures the
  orbit function `ẋ ↦ Ξ(x⁻¹ γ x) (1 + σ(x⁻¹ γ x))^{-r}` is integrable on `Z₀(γ)\⁰G`.

Both are universally quantified over the same data (`R.IsInnerType`, Iwasawa coordinates
`dI`, a Haar measure `μ` on `⁰G`, a regular `γ`), so the implication is uniform in `R` only.

## Sources and provenance

Provenance: derived. Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta
Math. 116 (1966), §16, p. 30, Theorem 4, proves that a seminorm `μ` on the bi-`K`-invariant
compactly supported smooth functions which is monotone and bounded by finitely many `L¹`
seminorms `∫ |q_i f| Ξ dx` (for `q_i` in the centralizer of `𝔨` in `U(𝔤_ℂ)`) is finite on the
weight `Ξ (1 + σ)^{-r}` for suitable `r`. His proof (p. 31) convolves the cut-offs of the
weight with a bi-`K`-invariant kernel `α`, uses `∫_K Ξ(x k y) dk = Ξ(x) Ξ(y)` and
`1 + σ(y⁻¹ x) ≤ (1 + σ(y))(1 + σ(x))`, and passes to the limit. The implication stated here is
that argument with the seminorms `sup |D f| Ξ⁻¹ (1 + σ)^s` in place of the `L¹` seminorms, and
with the orbital integral at a regular point (a monotone functional on nonnegative functions)
in place of `μ`.

The route the implication is meant to support: the premise has a proof from the theory of the
invariant integral that does not use the weight estimate (Wallach 1988, §7.4; see the page of
`RegularOrbitalIntegralTemperedStatement`), and the implication then gives the weight
estimate, which `RegularOrbitalWeightIntegrableStatement` records with its own sources
(Harish-Chandra 1975, §17; 1966, §17, Theorems 5–6).
