# Convergence of the orbital integrals of the weight `Ξ (1 + σ)^{-r}`

Module `Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement`. It states
`Langlands.RealReductive.RegularOrbitalWeightIntegrableStatement` and does not prove it.

## Statement

Let `R` be a real reductive group of inner type with `⁰G = R.zeroGroup`, let `dI` be a
choice of Iwasawa coordinates, and let `μ` be a Haar measure on `⁰G`. Write
`Ξ = RealReductiveGroup.sphericalXi dI` for the spherical function and `σ = R.cartanLength`
for the Cartan length, both restricted to `⁰G`. For every `γ ∈ ⁰G` that is regular
(`R.IsRegular`, nonvanishing Weyl discriminant) there is `r ≥ 0` with the following
property. For every `measures : OrbitalMeasureData μ γ` (a Haar measure on the centralizer
`Z₀(γ)` of `γ` in `⁰G` and a compatible measure on the coset space `Z₀(γ)\⁰G`), the orbit
function

`Z₀(γ) x ↦ Ξ(x⁻¹ γ x) (1 + σ(x⁻¹ γ x))^{-r}`

(`twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ` of the weight) is integrable for
`measures.quotient`.

## Sources and provenance

Provenance: derived. No source states this estimate on the scope of the statement. The
statement is the assertion for the groups `⁰G` of all real reductive groups of inner type,
and the passage from the settings of the sources below to that scope is part of what it
asserts. This file does not carry out that passage; it is sketched below with locators.

What the sources prove, and in which setting:
- Harish-Chandra, *Harmonic analysis on real reductive groups I. The theory of the constant
  term*, J. Funct. Anal. 19 (1975), §17, p. 145 (the primary source). For a group `G` of
  his class, a `θ`-stable Cartan subgroup `A` with split part `A_R` and a regular point
  `a ∈ A`, the integral `∫_{G/A_R} f(x a x⁻¹) dx*` in the definition of `′F_f(a)` is well
  defined for every Schwartz function `f` on `G`. Here `A` is a Cartan subgroup of the
  possibly disconnected group `G`, so `a` may lie outside `G⁰`. He derives this in one line
  from §17, Theorem 5, of the 1966 paper, "since `G = KG⁰`". So the 1975 text asserts
  convergence for Schwartz integrands, on the quotient by `A_R`, for his class. It writes
  out no separate argument for points `a` outside `G⁰`.
- His class is defined in §3, pp. 105–106: `𝔤` is reductive with `Ad(G)` in the connected
  complex adjoint group of `𝔤_ℂ`; the analytic subgroup of `[𝔤, 𝔤]` has finite centre;
  `[G : G⁰] < ∞`. A real reductive group `G` of inner type satisfies these conditions (the
  first is the inner-type condition; the analytic subgroup of `[𝔤, 𝔤]` is a connected
  semisimple linear group; `G` is open in the real points of an algebraic group, which
  have finitely many components by Whitney's theorem), and then so does `⁰G` by the
  Corollary of Lemma 3 in §3, p. 107.
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
  §17, Theorems 5 and 6, p. 32 (the secondary source). The setting is that of §7, p. 15:
  `G` is a connected Lie group whose Lie algebra `𝔤` is reductive, the analytic subgroup
  `K` attached to the `+1`-eigenspace `𝔨` of an involution `θ` of `𝔤` is compact, and
  `(k, X) ↦ k exp X` is a diffeomorphism of `K × 𝔭` onto `G`. Section 17, p. 32, assumes in
  addition that `G` is acceptable. The number `r₀` is the one fixed in §16. Theorem 5
  bounds, uniformly over the regular points `a` of a Cartan subgroup `A`, the integral of
  the weight `Ξ (1 + σ)^{-r₀}` over `G* = G/A₀`, where `A₀` is the centre of `A` (pp. 33
  and 110), multiplied by `|Δ(a)|`. Its proof applies Theorem 4 of §16 to seminorms built
  from the invariant integral on `A`. Theorem 6 gives
  `∫_{G/G_γ} Ξ(x γ x⁻¹)(1 + σ(x γ x⁻¹))^{-r₀} dẋ < ∞` for every semisimple element `γ` of
  `G`, where `G_γ` is the full centralizer of `γ` in `G` and `dẋ` an invariant measure on
  `G/G_γ`. The proof (pp. 32–35) passes through Lemma 23. These are the weight estimates,
  for connected acceptable groups with reductive Lie algebra and compact `K`.

The transfer to the scope of the statement (sketch):
- Regular elements. Let `γ ∈ ⁰G` be regular. As `Ad(γ)` lies in the connected complex
  adjoint group and its generalized `1`-eigenspace has dimension the rank, it is
  semisimple (its unipotent part lies in the identity component of the centralizer of its
  semisimple part, a maximal torus), and its fixed space `𝔥 = 𝔤^γ` is a Cartan subalgebra. So `γ` lies in the Cartan subgroup `H` of `⁰G`
  attached to `𝔥`, which can be taken `θ`-stable after conjugation in `⁰G`.
- The conjugating variable. `⁰G = K (⁰G)⁰` with `K` compact and `[⁰G : (⁰G)⁰]` finite, and
  `Ξ` and `σ` are bi-`K`-invariant, hence invariant under conjugation by `K`. So the
  integral over the cosets of `⁰G` is a finite sum of integrals over the cosets of
  `(⁰G)⁰`, with the same parameter `γ` and the same weight. This handles the components of
  the conjugating variable, not those of the parameter.
- The connected group. `(⁰G)⁰` is in the setting of the 1966 §7: its Lie algebra is
  reductive, the analytic subgroup attached to `𝔨` is the identity component of the
  compact group `K`, hence compact, and the Cartan decomposition holds. It need not be acceptable (the connected
  adjoint group of `𝔰𝔩₂(ℝ)` is not). In that case one passes to a finite covering group
  that is acceptable. Iwasawa coordinates, `Ξ` and `σ` pull back to those of the covering,
  and the orbit integrals of the weight change by finite positive factors. This passage
  is part of the transfer; §17 of the 1966 paper simply assumes acceptability.
- Parameters in `(⁰G)⁰`. For regular `γ ∈ (⁰G)⁰`, the 1966 Theorem 6, applied in the
  acceptable covering of `(⁰G)⁰`, gives the convergence over the quotient of `(⁰G)⁰` by
  `Z₀(γ) ∩ (⁰G)⁰`, the centralizer of `γ` in `(⁰G)⁰`, with `r = r₀`. By the bullet on the
  conjugating variable, this bounds the integral over `Z₀(γ)\⁰G`. The 1966 Theorem 5 gives
  the same through the quotient by the centre `A₀` of the Cartan subgroup, followed by a
  comparison of quotients as in the bullet on `H_R` below.
- Parameters outside `(⁰G)⁰`. A regular `γ` may lie in another component of `⁰G`: for
  instance `diag(2, −1/2)` is regular in the subgroup of `GL₂(ℝ)` defined by `|det| = 1`
  and lies in its component of negative determinant. The 1966 theorems concern elements
  of the connected group, and the 1975 §17 asserts convergence for Schwartz integrands at
  such points with the one-line argument quoted above. The treatment of these parameters
  is part of the transfer, and it is the main content that the statement adds to the
  sources. A route: run the proof of the 1966 Theorem 5 (Theorem 4 of §16 applied to the
  seminorms built from the invariant integral) with the invariant integral on the regular
  part of `H ∩ (⁰G)⁰γ`. Its inputs are the analogues, on that coset, of the bounds of the
  invariant integral that the 1966 proof quotes from Harish-Chandra's earlier papers,
  together with the Weyl integration formula of the disconnected group `⁰G`.
- From `H_R` to the full centralizer `Z₀(γ)`. The split part of `H` is
  `H_R = exp(𝔥 ∩ 𝔭 ∩ Lie(⁰G))`, with `𝔥` and `𝔭` taken in the ambient Lie algebra as in
  D14.1 and `RealReductiveGroup.cartanSplitSubspace`; it is the split part of the 1975 §8
  (p. 116) for the group `⁰G` itself. The intersection with `Lie(⁰G)` is needed: for
  `G = GL₂(ℝ)` and `γ = diag(2, −1/2)`, the space `𝔥 ∩ 𝔭` contains `(log 2) I`, whose
  exponential `2I` has determinant `4` and lies outside `⁰G`. By definition of the Cartan
  subgroup, `γ` fixes `𝔥` pointwise, so it centralizes `H_R`; as `H_R ⊆ ⁰G`, this gives
  `H_R ≤ Z₀(γ)`. Since
  `Ad(z)` commutes with `Ad(γ)` for `z ∈ Z₀(γ)`, `Z₀(γ)` normalizes `𝔥 = 𝔤^γ`; as the Weyl
  group of `H` is finite and `H/H_R` is compact, `Z₀(γ)/H_R` is compact. The integrand is
  constant on the cosets of `Z₀(γ)`, so integration in stages expresses the integral over
  `⁰G/H_R` as the integral over `⁰G/Z₀(γ)` times the finite positive mass of
  `Z₀(γ)/H_R`. The full centralizer need not contain `H` itself: in the finite group
  `S₃`, with Lie algebra `0`, the Cartan subgroup is `S₃`, while a transposition is regular
  with centralizer of order `2`.
- Sides and measures. The coset space `G/G_γ` with `x γ x⁻¹` corresponds to `Z₀(γ)\⁰G` with
  `x⁻¹ γ x` under `x ↦ x⁻¹`, which carries invariant quotient measures to invariant
  quotient measures up to a positive constant. Integrability depends neither on that
  constant nor on the normalization of the Haar measures in `OrbitalMeasureData`.
- The route through the 1975 paper (its §17 convergence carried out for the weight in
  place of a Schwartz function, on the quotient by `H_R`) meets the same two points: the
  acceptability of the connected group, and the parameters outside `(⁰G)⁰`.
- The statement asks for less than the sources in one respect: only regular elements,
  each with its own `r`, which is the form its use needs.
- The weight `Ξ (1 + σ)^{-r}` is the reciprocal of the weight `Ξ⁻¹ (1 + σ)^r` of the
  order-zero seminorms `ν_r(f) = sup |f| Ξ⁻¹ (1 + σ)^r` of Harish-Chandra's Schwartz space
  (Harish-Chandra 1966, §9, p. 19; the Library declaration is
  `Langlands.HarishChandraSchwartz.nu`). So `|f| ≤ ν_r(f) Ξ (1 + σ)^{-r}` whenever
  `ν_r(f) < ∞`.

## Relation to the design note and to other statements

- In the design note `notes/representation/real-reductive-groups-design.md`, the route of
  item S13.3 (a), `DiscreteSeriesCoefficientOrbitalStatement`, is "Harish-Chandra 1966,
  Theorem 6, p. 32, with S6.7". This statement is the weight estimate of that theorem, in
  the form the route uses, on the scope of S13.3.
  - `DiscreteSeriesCoefficientDecayStatement` (S6.7) supplies the order-zero estimates of a
    `K`-finite discrete series coefficient: `|c| ≤ ν_r(c) Ξ (1 + σ)^{-r}` for every `r`.
  - These estimates suffice. The orbit function of the coefficient is dominated by
    `ν_r(c)` times the orbit function of the weight, and this statement makes the latter
    integrable. So S6.7 together with this statement gives the absolute convergence of the
    orbital integrals of the coefficient at regular points.
  - The design note also explains how derivative estimates of `K`-finite coefficients
    follow from S6.7. They are not needed for this domination argument.
- Item S14.3 (a), `InvariantIntegralRegularityStatement`, also contains an
  absolute-convergence clause. It concerns functions of `R.schwartzSpace` (all derivative
  seminorms finite), on groups with connected real points, integrated over the coset space
  of a Cartan subgroup at the regular points of that subgroup.
  - On their common scope, S14.3 (a) is the convergence of `∫ f(x⁻¹ a x)` for Schwartz
    `f`. Since `|f| ≤ ν_r(f) Ξ (1 + σ)^{-r}`, this follows from the present statement by
    domination. On that scope the Cartan subgroup `H` is abelian, so `H ≤ Z₀(a)` at a
    regular `a ∈ H`, and the two quotients are related by integration in stages over
    `Z₀(a)/H`, as above.
  - Conversely, S14.3 (a) does not give the present statement in general. The weight's
    order-zero seminorms are `ν_s(w_r) = sup_g (1 + σ(g))^{s−r}`. They are infinite for
    `s > r` as soon as `σ` is unbounded on `⁰G`, that is, when `⁰G` is not compact. Then
    `w_r` is not in the Schwartz space. When `⁰G` is compact, `σ = 0`, `Ξ = 1` and `w_r`
    is the constant `1`.
- `DiscreteSeriesCoefficientDecayStatement` (S6.7) states order-zero estimates for the
  coefficients in S13.3, and a Schwartz convergence statement cannot be applied to the
  weight. That is why the weight form is stated here. It is also the form of
  Harish-Chandra's own estimate: in the 1966 paper, Theorem 5, p. 32, makes the integrals
  of Lemma 27, p. 37, well defined.
