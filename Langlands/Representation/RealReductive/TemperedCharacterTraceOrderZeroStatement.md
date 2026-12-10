# Tempered characters on continuous `K`-finite functions of order zero

Module `Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroStatement`. It
states `Langlands.RealReductive.TemperedCharacterTraceOrderZeroStatement` and does not prove
it.

## Statement

Let `R` be a real reductive group of inner type with `⁰G = R.zeroGroup` and
`K = R.maximalCompact ≤ ⁰G`. Let `dI` be a choice of Iwasawa coordinates and `μ` a Haar
measure on `⁰G`. Write `Ξ = RealReductiveGroup.sphericalXi dI` and `σ = R.cartanLength`. Let
`τ` be an irreducible Hilbert representation of `G` that is tempered for `μ` (`IsTempered`:
unitary on `⁰G`, with `K`-finite coefficients in `L^p(⁰G)` for every `p > 2`). Let the split
component `A_G` act on `τ` by the scalars `(χ a)⁻¹`, and let `Θ` be a regular character
function of `τ` (`IsRegularCharacterFunction τ χ μ Θ`).

Let `f : ⁰G → ℂ` satisfy three conditions:
- `f` is continuous;
- `f` is `K`-finite on both sides: the functions `g ↦ f(k₁ g k₂)`, `k₁, k₂ ∈ K`, span a
  finite-dimensional complex vector space (this is the definition of a `K`-finite function
  in Harish-Chandra 1966, §33, p. 77: "the left and right translates of `f`, under `K`, span
  a finite-dimensional space");
- every order-zero seminorm is finite: `ν_s(f) = sup_g |f(g)| Ξ(g)⁻¹ (1 + σ(g))^s < ∞` for
  every `s ≥ 0` (`Langlands.HarishChandraSchwartz.nu`, in the form of
  `DiscreteSeriesCoefficientDecayStatement`).

Then `g ↦ f(g) Θ(g)` is `μ`-integrable on `⁰G`. Moreover there are `n` and an orthonormal
family `v₁, …, vₙ` in the space of `τ` with the following properties:
- the span `W` of the `vᵢ` is stable under `τ(k)`, `k ∈ K`;
- each `vᵢ` is `K`-finite;
- each `g ↦ f(g) ⟪vᵢ, τ(g) vᵢ⟫` is `μ`-integrable;
- `∫_{⁰G} f Θ dμ = Σᵢ ∫_{⁰G} f(g) ⟪vᵢ, τ(g) vᵢ⟫ dμ(g)`.

The inner product is linear in the second argument, so `Σᵢ ⟪vᵢ, τ(g) vᵢ⟫` is the trace of the
compression `P_W τ(g) P_W` of `τ(g)` to `W`. The `K`-finiteness of each `vᵢ` follows from the
first property, since `W` is finite-dimensional. It is listed separately because that is the
form in which the statement is used.

The class of `f` contains the bi-`K`-finite functions of the Harish-Chandra Schwartz space of
`⁰G`. It also contains continuous functions that are not integrable on `⁰G`, such as the
normalized coefficients of the discrete series of `SL₂(ℝ)` of lowest weight `2`. For those the
operator `∫ f(g) τ(g) dg` is not defined as a Bochner integral, and the conclusion is
therefore stated with the compression to `W` rather than with `HasTraceOn`. When `f` is in
addition integrable, so that `τ(f) = ∫ f(g) τ(g) dg` exists, the right side is the trace of
the finite-rank operator `P_W τ(f) P_W`. If moreover `W` contains the `K`-isotypic subspaces
of `τ` for the `K`-types of `f` (as the `W` of the derivation below does), then
`τ(f) = P_W τ(f) P_W`, and the identity is the trace identity `tr τ(f) = ∫ f Θ` of
`HasTraceOn`. This is a remark on the meaning of the conclusion: the statement asserts the
existence of some `W` with the listed properties and does not assert that case separately.

The action of `A_G` by `(χ a)⁻¹` is the convention of
`DiscreteSeriesCoefficientCharacterPairingStatement`. It fixes the class of test functions in
`IsRegularCharacterFunction`.

## Sources and provenance

Provenance: derived. No source in the library states this identity for this class of
functions. The statement is the assertion for the groups `⁰G` of all real reductive groups of
inner type, for the Library's notion of temperedness and regular character function, and for
continuous functions of order zero; the passage from the sources below is part of what it
asserts. This file does not carry out that passage; it is sketched below with locators.

### What the sources prove, and in which setting

- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966). The
  setting is that of §7, p. 15: `G` is a connected Lie group with reductive Lie algebra, the
  analytic subgroup `K` attached to `𝔨` is compact, and `K × 𝔭 → G` is a diffeomorphism; from
  §17, p. 32, on, `G` is also acceptable. `C(G)` is his Schwartz space, defined by the
  seminorms `sup |f(g; u, v)| Ξ(g)⁻¹ (1 + σ(g))^r` of the derivatives of `f`.
  - Lemma 11, p. 16: there is `r ≥ 0` with `∫_G Ξ(x)² (1 + σ(x))^{-r} dx < ∞`.
  - Theorem 2, p. 20: `C_c^∞(G)` is dense in `C(G)`. So the tempered distributions, the
    continuous linear forms on `C(G)`, are the distributions continuous for the topology of
    `C(G)` on `C_c^∞(G)`.
  - Theorem 7, p. 38: an invariant `𝔷`-finite distribution `Θ` is tempered if and only if
    there is `s ≥ 0` with `sup (1 + σ(a))^{-s} |D(a)|^{1/2} |Θ(a)| < ∞`, the supremum over
    the regular points `a ∈ A_i′` of each Cartan subgroup `A_i` (`1 ≤ i ≤ r`), with `D` the
    discriminant. Its Corollary, pp. 38–39: for tempered `Θ`, the value `Θ(f)` at every
    `f ∈ C(G)` is given by the Weyl integration formula, a sum over the `A_i` of integrals of
    `Θ conj Δ_i` against the orbital functions `F_f` (proved by approximating `f` in `C(G)`
    by `C_c^∞(G)`).
  - Theorem 9, p. 51: for a tempered invariant `𝔷`-finite distribution `Θ` and a class `b` of
    irreducible representations of `K`, the `b`-component `Θ_b` is an analytic function with
    `|Θ_b(x)| ≤ c Ξ(x) (1 + σ(x))^m`. Its Corollary, p. 52: `Θ_b(f) = ∫ f Θ_b dx` for every
    `f ∈ C(G)` (from the approximation of `f` by `C_c^∞(G)` and Lemma 11).
  - Theorem 10, pp. 52–53: for an irreducible unitary tempered representation `π` there is
    `m ≥ 0` such that every coefficient of two `K`-finite vectors satisfies
    `|(φ, π(x) ψ)| ≤ c Ξ(x) (1 + σ(x))^m`. Its proof identifies `Θ_b(x) = tr(E_b π(x) E_b)`,
    with `E_b` the projection onto the `b`-isotypic subspace.
- N. Wallach, *Real reductive groups I* (1988), 8.1.2, p. 292, for an admissible finitely
  generated Hilbert representation `π` of a real reductive group in the sense of §2.1: for
  `f` in the space `𝒮(G)` of rapidly decreasing functions, `π(f)` is of trace class, and
  `Θ_π(f) = tr π(f)` is expressed through the analytic functions
  `Θ^γ_π(g) = tr(E_γ π(g) E_γ)`, `γ ∈ K^`, in formula 8.1.2 (1). These `f` are integrable,
  and the identity concerns smooth `f` only.

So Harish-Chandra gives the component identities `Θ_b(f) = ∫ f Θ_b` on the whole smooth
Schwartz space `C(G)`, which contains functions that are not integrable (the Corollary to
Theorem 9 has no integrability hypothesis on `f`), and Wallach gives the operator trace
formula on his space of smooth, integrable, rapidly decreasing functions. The gap filled by
the statement is the passage from these smooth classes to the larger class of continuous
functions on `⁰G` that are `K`-finite on both sides and whose order-zero seminorms `ν_s` are
all finite, with the identity in the form of the trace of a compression to a
finite-dimensional `K`-stable subspace.

### The derivation (sketch)

- *The `K`-types.* As `f` is `K`-finite on both sides, there is a finite set `F` of classes of
  irreducible representations of `K` with `f = e_F * f * e_F` on `⁰G`, `e_F` the sum of the
  characters `d(δ) conj χ_δ` (`δ ∈ F`) on `K`. Let `W` be the sum of the `δ`-isotypic
  subspaces of `τ` for `δ ∈ F`. It is finite-dimensional: `τ` restricted to `⁰G` is
  irreducible (`A_G` acts by scalars and `G = ⁰G A_G`) and unitary, hence admissible. Take an
  orthonormal basis `v₁, …, vₙ` of `W` and put `θ_F(g) = Σᵢ ⟪vᵢ, τ(g) vᵢ⟫ = tr(P_W τ(g) P_W)`,
  the sum of the functions `Θ_δ` of the 1966 Theorem 10 for `δ ∈ F`.
- *Both sides are continuous for one seminorm.* The sketch uses as an input the weighted
  integrability of the regular character on `⁰G`: there is `r` with `Θ Ξ (1 + σ)^{-r}`
  integrable on `⁰G` (an input formulated separately as the proposition
  `TemperedCharacterWeightIntegrableStatement`). Then
  `|∫ h Θ| ≤ ν_r(h) ∫ |Θ| Ξ (1 + σ)^{-r}` for every `h` with `ν_r(h) < ∞`. In particular
  `f Θ` is integrable. By `TemperedLpXiStatement`, applied to `τ` (admissible, as above),
  `τ` is tempered in the `Ξ` form `IsTemperedXi`: its `K`-finite coefficients are bounded
  by `c Ξ` on `⁰G` (in the 1966 setting, Theorem 10 gives `c Ξ (1 + σ)^m`). So
  `|θ_F| ≤ c Ξ` and, by the analogue on `⁰G` of the 1966 Lemma 11 (`r'` with
  `∫ Ξ² (1 + σ)^{-r'} < ∞`), `|∫ h θ_F| ≤ c' ν_{r'}(h)`. Each `f ⟪vᵢ, τ(·) vᵢ⟫` is
  integrable for the same reason.
- *Reduction to compact support.* Let `ψ_t` be bi-`K`-invariant cut-off functions in `σ`
  with `ψ_t = 1` on `{σ ≤ t}`, `0 ≤ ψ_t ≤ 1`, supported in `{σ ≤ t + 1}`. Then `ψ_t f` keeps
  the `K`-types of `f`, and `ν_r(f − ψ_t f) ≤ (1 + t)^{-1} ν_{r+1}(f) → 0`. By the previous
  bullet it suffices to prove the identity for continuous `f` of compact support with
  `f = e_F * f * e_F`.
- *Reduction to smooth functions.* For such `f`, convolution with a smooth approximate
  identity `φ_j` that is invariant under conjugation by `K`, followed by `e_F * · * e_F`,
  gives smooth `f_j` of support in a fixed compact set, with the same `K`-types, and
  `f_j → f` uniformly. Since `Θ` is locally integrable and `θ_F` is continuous, both sides
  pass to the limit. Each `f_j` extends to a test function in `TestFunction R χ` by
  `f_j(g a) = χ(a) f_j(g)`, so `IsRegularCharacterFunction` gives that `τ` has the trace
  `∫ f_j Θ` at `f_j` on `⁰G`. As `τ(f_j) = P_W τ(f_j) P_W` has finite rank,
  `tr τ(f_j) = Σᵢ ⟪vᵢ, τ(f_j) vᵢ⟫ = ∫ f_j θ_F`. This is the identity for `f_j`.
- *The inputs of the sketch.* The sketch uses three facts on `⁰G`: the weighted
  integrability of `Θ Ξ (1 + σ)^{-r}` above (formulated as
  `TemperedCharacterWeightIntegrableStatement`); the coefficient bound of
  `TemperedLpXiStatement` (module `Langlands.Representation.RealReductive.TemperedLpXi`),
  which the Library states as a proposition for admissible representations; and the
  integrability of `Ξ² (1 + σ)^{-r'}` on `⁰G`, the analogue of the 1966 Lemma 11, whose
  transfer to `⁰G` goes through `⁰G = K (⁰G)⁰` and the bi-`K`-invariance of `Ξ` and `σ`.
  These passages are part of the transfer.

## Relation to the design note and to other statements

In the design note `notes/representation/real-reductive-groups-design.md`, the route of item
S13.2 (b), `DiscreteSeriesCoefficientCharacterPairingStatement`, uses the trace of a
tempered representation at a normalized discrete series coefficient `b`. Such a `b` is
continuous and `K`-finite on both sides, and its order-zero seminorms are finite by
`DiscreteSeriesCoefficientDecayStatement` (S6.7), but it need not be integrable on `⁰G`. This
statement supplies the identity for that class: a nonzero `∫ b Θ` gives a nonzero
`∫ b(g) ⟪v, τ(g) v⟫ dg` for some `K`-finite `v`. The statement says nothing about discrete
series.
