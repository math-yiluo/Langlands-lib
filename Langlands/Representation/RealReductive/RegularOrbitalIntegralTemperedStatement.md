# Regular orbital integrals are tempered on nonnegative test functions

Module `Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedStatement`. It
states `Langlands.RealReductive.RegularOrbitalIntegralTemperedStatement` and does not prove
it.

## Statement

Let `R` be a real reductive group of inner type with `⁰G = R.zeroGroup`, let `dI` be a
choice of Iwasawa coordinates, and let `μ` be a Haar measure on `⁰G`. Write
`Ξ = RealReductiveGroup.sphericalXi dI` for the spherical function and `σ = R.cartanLength`
for the Cartan length, both restricted to `⁰G`. For words `left`, `right` in the Lie algebra
`R.zeroGroupLieAlgebra` of `⁰G` and a real `s`, the seminorm
`RealReductiveGroup.schwartzDerivativeSeminorm dI left right s f` is the weighted supremum
`sup_g |D f(g)| Ξ(g)⁻¹ (1 + σ(g))^s` in `[0, ∞]`, where `D` is the composite of the right
invariant derivatives of `right` followed by the left invariant derivatives of `left`
(`RealReductiveGroup.mixedInvariantDerivative`). `RealReductiveGroup.schwartzSpace dI` is the
Harish-Chandra Schwartz space of `⁰G`: smooth functions all of whose seminorms with `s ≥ 0`
are finite.

For every regular `γ ∈ ⁰G` (`R.IsRegular`, nonvanishing Weyl discriminant) there are a
natural number `n`, words `left i`, `right i` and reals `s i` for `i < n`, with the following
property. For every `measures : OrbitalMeasureData μ γ` (a Haar measure on the centralizer
`Z₀(γ)` of `γ` in `⁰G` and a compatible measure on the coset space `Z₀(γ)\⁰G`) there is a
constant `C ≥ 0` such that

`∫⁻ ‖f(x⁻¹ γ x)‖ₑ d(measures.quotient)(Z₀(γ) x) ≤ C · ∑_{i < n} schwartzDerivativeSeminorm dI (left i) (right i) (s i) f`

for every real function `f ≥ 0` on `⁰G` with compact support whose complexification lies in
`RealReductiveGroup.schwartzSpace dI`. The integrand is the orbit function
`twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ f`.

Remarks on the form:
- The left side is a lower integral in `[0, ∞]` and the right side is finite for such `f`
  (a seminorm with `s < 0` is at most the one with `s = 0`). So the statement asserts that
  the orbital integral of `f` converges, and bounds it.
- The words and exponents are chosen before the orbital measures and the constant after
  them. Two choices of `measures` differ by positive constant factors on the quotient, so
  this order costs nothing.
- Only nonnegative `f` are asked for. For them the lower integral is the orbital integral
  itself, and the statement says that `f ↦ ∫ f(x⁻¹ γ x)` is a positive functional on the
  compactly supported Schwartz functions that is continuous for the Schwartz topology (the
  topology of `RealReductiveGroup.schwartzTopology dI` is defined by these seminorms). For a
  function of either sign, the absolute convergence of its orbital integral is not part of
  this statement.

## Sources and provenance

Provenance: derived. No source states the bound on the scope of the statement. The statement
is the assertion for the groups `⁰G` of all real reductive groups of inner type, and the
passage from the settings of the sources below to that scope is part of what it asserts.
This file does not carry out that passage; it is sketched below with locators.

What the sources prove:
- N. R. Wallach, *Real reductive groups I*, Academic Press, 1988, §7.4 (the primary source).
  For a real reductive group `G` in the sense of his §2.1, a Cartan subgroup `H` and a
  Schwartz function `f`, he puts `F_f^H(h) = Δ_H(h) ∫_{G/H} f(g h g⁻¹) dg_H` (7.4.8 (1),
  p. 249), on the set where the integral converges absolutely.
  - Lemma 7.4.3, pp. 244–245, bounds `∫ (1 + log ‖g‖)^{-d} Ξ(g) dg` over the sets `(G'')_ε`
    near the regular elliptic set. With it, Lemma 7.4.5, p. 246, bounds `∫_{T_ε} |F_f^T|` for
    a compact Cartan subgroup `T` by `C ε^{-u} σ_d(f)`, a Schwartz seminorm.
  - Theorem 7.4.6, p. 247: for compact `T`, `F_f^T` lies in the space `B(T')` of 7.A.4.2 for
    `f ∈ C_c^∞(G)`, and `f ↦ F_f^T` extends to a continuous map of the Schwartz space `𝒞(G)`
    into `B(T')`. The proof applies Lemma 7.A.4.2, pp. 278–280, to the differential
    equations 7.4.6 (1), with Lemma 7.4.5 as input; the note on p. 247 records that this proof
    avoids the characters of the discrete series.
  - For a general Cartan subgroup `H`, 7.4.8–7.4.10, pp. 248–250, reduce to the compact case
    on the centralizer `M` of the split part through the constant term (7.4.10 (1)), and the
    Theorem of 7.4.10, p. 250, states: the integral defining `F_f^H` for `f ∈ C_c^∞(G)`
    converges absolutely on the set `H''` (containing the regular points of `H`) and defines
    an element of the Schwartz space `𝒞(H'')`, and `f ↦ F_f^H` extends to a continuous map of
    `𝒞(G)` into `𝒞(H'')`. In 7.4.5 and 7.4.8 he assumes that the relevant `ρ` is integral,
    which holds after passing to a finite covering group.
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
  §18, Lemma 26, p. 35 (proof pp. 35–36), proves the same continuity for a connected
  acceptable group whose Lie algebra is reductive and whose `K` is compact: for every
  continuous seminorm `ν₀` of `𝒞(A'(I))` there is a continuous seminorm `ν` of `𝒞(G)` with
  `ν₀(F_f) ≤ ν(f)` for `f ∈ C_c^∞(G)`. His proof passes through [4(o), Theorem 3], which rests
  on the discrete-series characters.

From continuity to the bound: a continuous seminorm on `𝒞(G)` is bounded by a constant times
a finite sum of the defining seminorms `sup |D f| Ξ⁻¹ (1 + σ)^s` (with `D` running over left
and right invariant differential operators, which the words `left`, `right` span). Evaluating
`F_f^H` at a fixed regular `h` is a continuous seminorm of `𝒞(H'')`. For `f ≥ 0` the integral
in `F_f^H(h)` has a nonnegative integrand and `Δ_H(h) ≠ 0`, so
`∫_{G/H} f(g h g⁻¹) dg_H = |Δ_H(h)|⁻¹ |F_f^H(h)|` is bounded by finitely many seminorms of `f`.

The transfer to the scope of the statement (sketch):
- Regular elements. A regular `γ ∈ ⁰G` lies in the Cartan subgroup `H` of `⁰G` attached to
  the Cartan subalgebra `𝔤^γ`, which can be taken `θ`-stable after conjugation in `⁰G`; see
  the page of `Langlands.RealReductive.RegularOrbitalWeightIntegrableStatement` for this
  step.
- The group. Wallach's class (2.1.1, p. 42) consists of the finite coverings of open
  subgroups of the real points of algebraic groups defined over `ℝ` and stable under
  conjugate transpose; Harish-Chandra's 1966 setting is that of §7, p. 15, with
  acceptability assumed in §18. Fitting `⁰G` into these classes is part of the transfer, and
  so is the `ρ`-integrality assumption of Wallach, met in a finite covering. Iwasawa
  coordinates, `Ξ`, `σ` and the seminorms pull back to a covering, and orbital integrals of
  pulled back functions change by finite positive factors.
- From `G/H` to `Z₀(γ)\⁰G`. The integral over `⁰G/H` with `g γ g⁻¹` corresponds to the
  integral over `H\⁰G` with `x⁻¹ γ x` under `x = g⁻¹`. The split part `H_R` of `H` lies in
  `Z₀(γ)` and `Z₀(γ)/H_R` is compact, so integration in stages compares the integrals over
  `H_R\⁰G`, `H\⁰G` and `Z₀(γ)\⁰G` up to finite positive factors, as on the page of
  `RegularOrbitalWeightIntegrableStatement`. For `f ≥ 0` all these integrals are lower
  integrals, so the comparison needs no convergence hypothesis.
- Parameters outside `(⁰G)⁰`. A regular `γ` may lie in a component of `⁰G` other than the
  identity component. Wallach's groups may be disconnected and his `H` is a Cartan subgroup
  of the disconnected group, so his theorems cover `γ` in such components within his class.
  Harish-Chandra's 1966 lemma concerns connected groups. The page of
  `RegularOrbitalWeightIntegrableStatement` discusses these parameters.
- Sides and measures. Integrability and finiteness depend neither on the normalization of the
  Haar measures in `OrbitalMeasureData` nor on the positive constant relating invariant
  measures on the two coset spaces; they change `C` only.

## Relation to other statements

- `Langlands.RealReductive.RegularOrbitalWeightIntegrableStatement` (the integrability of the
  orbit function of the weight `Ξ (1 + σ)^{-r}` at regular points) follows from this
  statement, by smoothing cut-offs of the weight on both sides with compactly supported
  kernels and passing to the limit. That passage is Harish-Chandra's proof of Theorem 4 of
  the 1966 paper (§16, p. 31), with weighted suprema in place of his `L¹` seminorms. This file
  does not prove the implication.
- The sources prove this statement without the weight estimate: Wallach's argument uses
  Lemma 7.4.3 (an integral of `Ξ (1 + log ‖g‖)^{-d}` over a neighborhood of the elliptic
  set, with all of `G` integrated), not the convergence of the weight's orbital integrals.
