# Tempered characters against the weight `Ξ (1 + σ)^{-r}`

Module `Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement`. It
states `Langlands.RealReductive.TemperedCharacterWeightIntegrableStatement` and does not prove
it.

## Statement

Let `R` be a real reductive group of inner type with `⁰G = R.zeroGroup`, let `dI` be a
choice of Iwasawa coordinates, and let `μ` be a Haar measure on `⁰G`. Write
`Ξ = RealReductiveGroup.sphericalXi dI` and `σ = R.cartanLength`. Let `τ` be an irreducible
Hilbert representation of `G` that is tempered for `μ` (`IsTempered`: unitary on `⁰G`, with
`K`-finite coefficients in `L^p(⁰G)` for every `p > 2`). Let the split component `A_G` act
on `τ` by the scalars `(χ a)⁻¹`, and let `Θ` be a regular character function of `τ`
(`IsRegularCharacterFunction τ χ μ Θ`). Then there is `r ≥ 0` such that
`g ↦ Θ(g) Ξ(g) (1 + σ(g))^{-r}` is `μ`-integrable on `⁰G`.

The action of `A_G` by `(χ a)⁻¹` is the convention of `DiscreteSeriesCoefficientCharacterPairingStatement`.
It fixes the class of test functions in `IsRegularCharacterFunction`. Irreducibility makes
the character an eigendistribution of the centre of the enveloping algebra, which is what
the source needs.

## Sources and provenance

Provenance: derived. No source states this integrability on the scope of the statement. The
statement is the assertion for the groups `⁰G` of all real reductive groups of inner type and
for the Library's notion of temperedness (`K`-finite coefficients in `L^{2+ε}`); the passage
from the settings of the sources below to that scope is part of what it asserts. This file
does not carry out that passage; it is sketched below with locators.

### What the sources prove, and in which setting

- N. Wallach, *Real reductive groups I* (1988), §8.6, Harish-Chandra's basic inequality, for
  the real reductive groups of §2.1 (the definition the Library's `RealReductiveGroup`
  follows). Theorem 8.6.1, p. 320: a central `Z(𝔤)`-finite distribution `T` is tempered if
  and only if `|d(h)|^{1/2} |F_T(h)| ≤ C (1 + σ(h))^d` on every `θ`-stable Cartan subgroup.
  Corollary 8.6.3, p. 322: then `|d(x)|^{1/2} |F_T(x)| ≤ C (1 + σ(x))^d` on the whole regular
  set; its proof compares the length of a conjugate `g h g⁻¹` with that of `h`. Here `F_T` is
  the locally integrable function representing `T` (Harish-Chandra's regularity theorem,
  §8.4) and `d` the Weyl discriminant. Remark 8.5.3, p. 314: the character of an irreducible
  tempered representation is a tempered distribution.
- Harish-Chandra, *Harmonic analysis on real reductive groups I. The theory of the constant
  term*, J. Funct. Anal. 19 (1975).
  - His class of groups is defined in §3, pp. 105–106: `𝔤` is reductive with `Ad(G)` in the
    connected complex adjoint group of `𝔤_ℂ`; the analytic subgroup of `[𝔤, 𝔤]` has finite
    centre; `[G : G⁰] < ∞`. A real reductive group `G` of inner type in the Library's sense
    satisfies these conditions: its Lie algebra is reductive by the linear real reductive
    structure; the first condition is the inner-type condition; the analytic subgroup of
    `[𝔤, 𝔤]` is a connected semisimple linear group, so its centre is finite; and `G` is an
    open subgroup of the real points of an algebraic group, which have finitely many
    components by Whitney's theorem. The Corollary of Lemma 3 in §3, p. 107, which starts
    from a group satisfying these conditions, then puts `⁰G` in the class as well.
  - §17, p. 145: on his class, the orbital integrals `∫_{G/A_R} f(a^x) dx*` of Schwartz
    functions `f` converge at the regular points of a `θ`-stable Cartan subgroup `A`, by the
    1966 Theorem 5 "since `G = K G⁰`", and §17, Theorem 1, concerns the resulting orbital
    transform `′F_f` of Schwartz functions. These are statements about Schwartz integrands;
    a fixed weight `Ξ (1 + σ)^{-r}` is not a Schwartz function on a noncompact group (see the
    last bullet of the sketch).
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), for
  the connected reductive groups of §7 (p. 15), with acceptability from §17 on:
  - Theorem 7, p. 38. An invariant `𝔷`-finite distribution `Θ` is tempered if and only if,
    on each Cartan subgroup `A_i`, `sup_{a ∈ A_i'} (1 + σ(a))^{-s} |D(a)|^{1/2} |Θ(a)| < ∞`
    for some `s ≥ 0`. Here temperedness of a distribution is continuity on `C(G)`.
  - The Corollary, pp. 38–39. A tempered `Θ` extends to the Schwartz space `C(G)`, by the
    Weyl integration formula `Θ(f) = Σ_i c_i ∫_{A_i} Φ_i F_{f,i} da`.
  - Lemma 25, pp. 35–36. For a Cartan subalgebra `𝔥`, with the function `D_𝔥` on `G` of the
    1966 paper (defined there after [4 (q), Lemma 35]), `f ↦ ∫ |f| |D_𝔥|^{-1/2} dx` is a
    continuous seminorm on `C(G)`.
  - Theorem 5, p. 32. `|Δ(a)| ∫ Ξ(a^{x*})(1 + σ(a^{x*}))^{-r₀} dx*` is bounded on the
    regular set of each Cartan subgroup, `r₀` the number of §16.

### The transfer to the scope of the statement (sketch)

- *From the Library's temperedness to tempered distributions.* `TemperedLpXiStatement` is
  the link between the `L^{2+ε}` definition (`IsTempered`) and the `Ξ`-form estimates of the
  `K`-finite coefficients that the sources use. With those estimates the character of `τ` on
  `⁰G` is a tempered distribution (Wallach, 8.5.3). It is invariant, and `Z(𝔤)`-finite since
  `τ` is irreducible; `τ` stays irreducible on `⁰G` because `A_G` acts by scalars and
  `G = ⁰G A_G`.
- *The function `Θ`.* Every smooth compactly supported function on `⁰G` is the restriction
  of a test function in `TestFunction R χ` (extend by `f(g a) = χ(a) f(g)`), so
  `IsRegularCharacterFunction` says that `Θ` is locally integrable on `⁰G` and represents the
  character of `τ` on `⁰G`. Two locally integrable functions representing the same
  distribution agree almost everywhere, so `Θ = F_T` almost everywhere, `F_T` as in Wallach
  §8.4.
- *The character bound.* Wallach's Corollary 8.6.3, applied to the group `⁰G` (a real
  reductive group in the Library's sense, `RealReductiveGroup.zeroReductive`), gives
  `|Θ| ≤ C (1 + σ)^d |d|^{-1/2}` almost everywhere on `⁰G`. On the connected acceptable groups
  of the 1966 paper (§7, p. 15, and §17, p. 32) this is Theorem 7, with `|D_𝔥|` on each Cartan piece (Lemma 25).
- *The weight.* It remains to see that `∫_{⁰G} |d|^{-1/2} Ξ (1 + σ)^{d−r} dμ < ∞` for `r`
  large. By the Weyl integration formula, with Harish-Chandra's quotients `⁰G/H_{i,R}` by
  the split parts `H_{i,R} = exp(𝔥_i ∩ 𝔭 ∩ Lie(⁰G))` (as in D14.1 and
  `RealReductiveGroup.cartanSplitSubspace`) of finitely many `θ`-stable Cartan subgroups
  `H_i` of `⁰G`, this integral is a
  finite sum of the integrals over `H_i` of `|d(h)|^{1/2}` times the integral of
  `Ξ (1 + σ)^{d−r}` over the conjugates of `h` (`d` is constant on conjugacy classes). The
  length comparison of Wallach's proof of 8.6.3 (`‖g h g⁻¹‖ ≥ ‖h‖` for a suitable norm,
  whose logarithm is comparable with `σ`) gives `1 + σ(x h x⁻¹) ≥ c (1 + σ(h))` with `c > 0`,
  so for `r ≥ d + r₀` the weight at `x h x⁻¹` is at most a constant times
  `(1 + σ(h))^{d+r₀−r}` times `Ξ (1 + σ)^{-r₀}` there.
- *The uniform orbital bound (a step of the transfer).* The previous bullet needs one
  exponent `r₀` and a bound of `|d(h)|^{1/2} ∫_{⁰G/H_{i,R}} Ξ (1 + σ)^{-r₀}(x h x⁻¹) dx*`
  uniform in the regular `h ∈ H_i`. The 1966 Theorem 5 (p. 32) gives exactly such a
  uniform bound, with `r₀` the number of §16, in its connected acceptable setting and on
  the quotient `G/A₀` by the centre `A₀` of the Cartan subgroup (p. 110). The 1975 §17 does
  not give it: it treats Schwartz integrands. Nor does
  `RegularOrbitalWeightIntegrableStatement`, whose exponent is chosen after the regular
  parameter and which bounds no integral uniformly. The transfer has to extend the
  estimate of the 1966 §§16–17 to the regular parameters of all Cartan subgroups of `⁰G`,
  including those outside `(⁰G)⁰`, through the passages listed for
  `RegularOrbitalWeightIntegrableStatement` (the conjugating variable, a finite acceptable
  covering of `(⁰G)⁰`, the parameters outside `(⁰G)⁰`), keeping the exponent and the
  constant uniform. It also has to compare the quotient `G/A₀` with `⁰G/H_{i,R}`: in each
  setting the integrand is constant on the cosets of the Cartan subgroup `A`, whose centre
  `A₀` contains its split part `A_R` (which `A` centralizes), and `A/A_R` is compact; so
  the quotients by `A₀` and by `A_R` differ by integration in stages over compact groups,
  and the passage from the connected group to `⁰G` uses `⁰G = K (⁰G)⁰` and the
  bi-`K`-invariance of `Ξ` and `σ`, as for `RegularOrbitalWeightIntegrableStatement`.
- *The split integral.* Finally `H_i = H_{i,I} H_{i,R}` with
  `H_{i,I}` compact and `σ(h_I exp Y) = ‖Y‖`, and `∫ (1 + ‖Y‖)^{d+r₀−r} dY` over
  `𝔥_i ∩ 𝔭` converges once `r > d + r₀ + dim 𝔥_i ∩ 𝔭`.
- A fixed weight `Ξ (1 + σ)^{-r}` has infinite order-zero seminorms above `r` when `σ` is
  unbounded, so the continuity of `Θ` on the Schwartz space does not give this statement by
  itself; the bound has to be carried out for the weight, with additional powers of
  `1 + σ`, as above.

## Relation to the design note and to other statements

In the design note `notes/representation/real-reductive-groups-design.md`, the route of item
S13.2 (a), `DiscreteSeriesCoefficientCharacterPairingStatement`, reads: "Tempered invariant
eigendistributions extend to `𝒞(G)` (Harish-Chandra 1966, Theorem 7 and its Corollary,
pp. 38–39), with the bound of Lemma 26, pp. 35–36, and Theorem 5, p. 32, and the estimates
of S6.7 for `b`". This statement is the part of that route about the character alone. With
the bound of a discrete series coefficient `b` by `ν_r(b) Ξ (1 + σ)^{-r}` from
`DiscreteSeriesCoefficientDecayStatement` (S6.7), it gives the integrability of `b Θ` in
S13.2 (a). It says nothing about discrete series.
