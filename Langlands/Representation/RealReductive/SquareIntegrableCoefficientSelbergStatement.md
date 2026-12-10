# The Selberg principle for square-integrable `K`-finite, `Z(𝔤_ℂ)`-finite coefficients

Module `Langlands.Representation.RealReductive.SquareIntegrableCoefficientSelbergStatement`. It
states `Langlands.RealReductive.SquareIntegrableCoefficientSelbergStatement` and does not prove
it.

## Statement

Let `R` be a real reductive group of inner type with `⁰G = R.zeroGroup` and maximal compact
subgroup `K = R.maximalCompact`, and let `μ` be a Haar measure on `⁰G`. Let `π` be a Hilbert
representation of `G` and suppose the following.

- `π(k)` preserves the inner product for every `k ∈ K`.
- `dπ : 𝔤_ℂ → End(harishChandraSpace R π.toFrechet)` is a Lie algebra map whose value on
  `1 ⊗ X`, `X ∈ 𝔤`, is the derivative `lieDerivativeFrechet R π.toFrechet X` of `π` on the
  smooth `K`-finite vectors.
- `x` is a `K`-finite vector. `y` is a smooth `K`-finite vector (an element of
  `harishChandraSpace R π.toFrechet`) that is `Z(𝔤_ℂ)`-finite for `dπ`
  (`IsEnvelopingCenterFinite R dπ`).
- The coefficient `c(g) = ⟪x, π(g) y⟫` is square integrable on `⁰G` for `μ`.

Then for every regular `γ ∈ ⁰G` that is not elliptic (regular, without compact centralizer
in `⁰G`) and every `measures : OrbitalMeasureData μ γ`, the orbital integral
`orbitalIntegralOn measures c = ∫_{Z₀(γ)\⁰G} c(x⁻¹ γ x)` is `0`.

There is no irreducibility hypothesis, no discrete-series hypothesis, and no unitarity beyond
`K`.

The hypotheses serve two purposes.
- **The mathematics.** Square integrability, finiteness under `Z(𝔤_ℂ)`, and finiteness under
  `K` on both sides are what Harish-Chandra's theorem needs. Right `K`-finiteness of `c` comes
  from the `K`-finiteness of `y`, since `c(gk) = ⟪x, π(g) π(k) y⟫`. Left `K`-finiteness comes
  from that of `x` together with unitarity on `K`, since `c(kg) = ⟪π(k⁻¹) x, π(g) y⟫`.
- **The formulation.** Smoothness of `y`, the map `dπ`, the inner-type hypothesis and the Haar
  measure are needed to express `Z(𝔤_ℂ)`-finiteness and orbital integrals in the Library's
  terms.

The coset spaces of centralizers carry the Borel structure that `OrbitalMeasureData` uses
(module `OrbitalIntegral`), so the statement uses that structure on `⁰G` as well.

## Sources and provenance

Provenance: derived. No source states the vanishing on the scope of the statement. The
statement is the assertion for the groups `⁰G` of all real reductive groups of inner type,
and the passage from the settings of the sources below to that scope is part of what it
asserts. This file does not carry out that passage; it is sketched below with locators.

### What the sources prove, and in which setting

- Harish-Chandra, *Harmonic analysis on real reductive groups I. The theory of the constant
  term*, J. Funct. Anal. 19 (1975) (the primary source for the vanishing).
  - His class of groups is defined in §3, pp. 105–106: `𝔤` is reductive with `Ad(G)` in the
    connected complex adjoint group of `𝔤_ℂ`; the analytic subgroup of `[𝔤, 𝔤]` has finite
    centre; `[G : G⁰] < ∞`. A real reductive group `G` of inner type satisfies these
    conditions (the first is the inner-type condition; the analytic subgroup of `[𝔤, 𝔤]` is
    a connected semisimple linear group; `G` is open in the real points of an algebraic
    group, which have finitely many components by Whitney's theorem), and then so does `⁰G`
    by the Corollary of Lemma 3 in §3, p. 107.
  - §18, p. 147, defines cusp forms. Let `𝒫` be the set of all parabolic subgroups `P` of
    `G` of parabolic rank `prk P ≥ 1`; `f ∈ 𝒞(G)` is a cusp form if its constant term `f^P`
    vanishes for every `P ∈ 𝒫`. This includes `P = G` when the split component of `G` is
    nontrivial, and then `f^G = f` (compare §25, Lemma 1, p. 173, which lists `f^G` when
    `prk G > 0`). For `⁰G`, whose split component is trivial, `prk P ≥ 1` means `P ≠ ⁰G`,
    so on `⁰G` the condition is the vanishing of the constant terms along the proper
    parabolic subgroups.
  - §18, Theorem 1, p. 147: on his class, every `𝔷`-finite function in the Schwartz space
    `𝒞(G)` is a cusp form.
  - The orbital integral through the constant term: for a `θ`-stable Cartan subgroup `A`
    with `𝔞_R ≠ 0` and a parabolic subgroup `P = MAN` in `𝒫(A_R)`, §17, p. 146 (from §8,
    Lemma 2, p. 116, and Theorem 5 of the 1966 paper) writes `′F_f(a)` as an integral over
    `M` built from the constant term `f^{(P)}` of `f` along `P`. Here
    `′F_f(a) = ′Δ_I(a) Δ_+(a) ∫_{G/A_R} f(a^x) dx*` (§17, p. 145), and `A = A_I A_R` with
    `A_I = A ∩ K` compact (§8, p. 116).
  - §18, proof of Theorem 1, p. 148, with §8, Lemma 3, p. 117, and §17: for a cusp form `f`
    and `P ∈ 𝒫(A_R)`, `f^P = 0`, hence `′F_f^A = 0`. Since `prk P = dim A_R`, this applies to
    every `θ`-stable Cartan subgroup `A` with `A_R ≠ {1}`.
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §33
  ("Proof of a conjecture of Selberg"), Theorem 11, p. 78 (the source for the passage from
  `L²` to the Schwartz space, and the secondary source for the vanishing). The setting is
  that of §7, p. 15: `G` is a connected Lie group with reductive Lie algebra, the analytic
  subgroup `K` attached to `𝔨` is compact, and `K × 𝔭 → G` is a diffeomorphism; from §17,
  p. 32, on, where the invariant integral enters, `G` is also assumed acceptable. There: if `γ` is a semisimple element that is not elliptic and
  `f ∈ L²(G)` is `K`-finite (on both sides) and `𝔷`-finite, then `f ∈ C(G)`, and the integral
  of `f(γ^ẋ)` over `G/G_γ` exists and is zero.
  - It is obtained by combining Corollary 3 of Lemma 64 (the vanishing for such functions in
    `C(G)`) with Corollary 1 of Lemma 65 (`f ∈ C(G)`), p. 77.
  - Harish-Chandra writes `x γ x⁻¹` on `G/G_γ`. Under `x ↦ x⁻¹` this corresponds to the
    `x⁻¹ γ x` on `Z₀(γ)\⁰G` used here.
- J. Arthur, *The characters of discrete series as orbital integrals*, Invent. Math. 32
  (1976). The paper is the file
  `Arthur--The characters of discrete series as orbital integrals--1976.pdf`, SHA256
  `87c2d432a78ccc4143b790a849891eb05f763eff0b7e5cd5bd5d8df49740e9a8`. Its two passages used
  here have different standing hypotheses.
  - p. 205, formula (1). For the introduction only, `G` is a real form of a simply
    connected complex semisimple group, and square integrable representations of `G` are
    assumed to exist. Formula (1) recalls Harish-Chandra's evaluation of the orbital
    integrals, over `T_R\G` with `x⁻¹ h x`, of a matrix coefficient of a square integrable
    representation at a regular semisimple `h`, where `T = T_I T_R` is the `θ`-stable Cartan
    subgroup centralizing `h`, `T_I` compact and `T_R` a vector group. The vanishing for a
    noncompact Cartan subgroup is "the Selberg principle".
  - §9, p. 255. Here `G` is in Harish-Chandra's class as recalled in §1, pp. 207–208
    (reductive Lie algebra, `Ad(G)` in the connected complex adjoint group, finite centre of
    the analytic subgroup of `[𝔤, 𝔤]`, `[G : G⁰] < ∞`), and §9 assumes moreover
    `rank G = rank K`. For an irreducible unitary square integrable class `ω`, the space
    `𝒞_ω(G)` is the closed subspace of the Schwartz space spanned by the `K`-finite matrix
    coefficients of `ω`. The proof of Theorem 9.1, case `p = 0`, states for `f ∈ 𝒞_ω(G)`:
    "if `T` is not compact, `∫_{T_R\G} f(x⁻¹ h x) dx = 0`", citing Harish-Chandra's
    Theorem 11.

### The transfer to the scope of the statement (sketch)

- *The function.* The coefficient `c` restricted to `⁰G` is `K`-finite on both sides (see
  the Statement). It is `𝔷`-finite for the centre `𝔷` of `U(⁰𝔤_ℂ)`: by smoothness of `y`
  and the agreement of `dπ` with the derivative of `π`, the right derivative of `c` by
  `u ∈ U(𝔤_ℂ)` is `g ↦ ⟪x, π(g) dπ(u) y⟫`, so the right translates of `c` under `Z(𝔤_ℂ)`
  span a finite-dimensional space; `𝔷 ⊆ Z(𝔤_ℂ)`, and on functions the centre acts on the
  left and on the right through the same operators up to the principal anti-automorphism.
- *Schwartz membership on `⁰G`.* Restricted to each component `k (⁰G)⁰`, `k ∈ K`, the left
  translate `c(k ·)` is again square integrable, `K⁰`-finite on both sides and `𝔷`-finite on
  the connected group `(⁰G)⁰`, which is in the setting of the 1966 §7 (its centre is
  compact). The 1966 Corollary 1 of Lemma 65, applied there, gives `c ∈ 𝒞(⁰G)`; where the
  1966 argument uses acceptability, one first passes to a finite acceptable covering of
  `(⁰G)⁰`, to which `c` and the seminorms pull back. This passage is part of the transfer.
- *Cusp form.* The 1975 §18, Theorem 1, applied to `⁰G`, makes `c` a cusp form.
- *Vanishing.* Let `γ ∈ ⁰G` be regular and not elliptic, `𝔥 = 𝔤^γ` its Cartan subalgebra and
  `H` the corresponding `θ`-stable Cartan subgroup of `⁰G` (after conjugation). Its split
  part is `H_R = exp(𝔥 ∩ 𝔭 ∩ Lie(⁰G))`, with `𝔥` and `𝔭` in the ambient Lie algebra as in
  D14.1 and `RealReductiveGroup.cartanSplitSubspace`; this is the split part of the 1975 §8
  for the group `⁰G`, and the intersection with `Lie(⁰G)` removes the split centre of `𝔤`
  (whose exponentials, such as `2I` in `GL₂(ℝ)`, lie outside `⁰G`). Then `H_R ≤ Z₀(γ)`
  and `Z₀(γ)/H_R` is compact (`Z₀(γ)` normalizes `𝔥`, the Weyl group is finite, and
  `H/H_R ≅ H_I` is compact). As `Z₀(γ)` is not compact, `H_R` is nontrivial, and in `⁰G`,
  whose split component is trivial, it is not central. The 1975 argument gives `′F_c^H = 0`;
  dividing by `′Δ_I(γ) Δ_+(γ) ≠ 0` gives `∫_{⁰G/H_R} c(x γ x⁻¹) dx* = 0`.
- *Quotients.* The integrand is constant on the cosets of `Z₀(γ)`, so integration in stages
  over the compact `Z₀(γ)/H_R`, with compatible invariant measures, relates the integral over
  `⁰G/H_R` to the one over the full-centralizer quotient by a positive finite factor, and
  `x ↦ x⁻¹` turns `G/G_γ` with `x γ x⁻¹` into `Z₀(γ)\⁰G` with `x⁻¹ γ x`. So the two
  vanishing assertions agree.
- The secondary route is the 1966 Theorem 11 itself, for parameters `γ` in `(⁰G)⁰`, after
  the passage to `(⁰G)⁰` (through `⁰G = K (⁰G)⁰`, replacing `c` by its conjugates
  `c(k⁻¹ · k)`, `k ∈ K`, which have the same properties) and to a finite acceptable
  covering. The 1966 paper
  treats elements of the connected group only, so parameters outside `(⁰G)⁰` (for
  instance `diag(2, −1/2)` in the subgroup of `GL₂(ℝ)` defined by `|det| = 1`) are left to
  the route through the 1975 paper, whose Cartan subgroups are those of the possibly
  disconnected group; that step is part of the transfer. Arthur's formula (1) and its use
  on p. 255 are the discrete-series case.
- The statement asks only for the regular elements, which is the case its use needs.

## Relation to the design note and to other statements

In the design note `notes/representation/real-reductive-groups-design.md`, the route of item
S13.3 (c), `DiscreteSeriesCoefficientOrbitalStatement`, is "Harish-Chandra 1966, Theorem 11,
p. 78 (from Corollary 3 of Lemma 64 and Corollary 1 of Lemma 65, p. 77): a `K`-finite,
`𝔷`-finite function in `L²` has vanishing orbital integrals at every semisimple non-elliptic
element". This statement is the vanishing in that theorem for coefficients, at regular
elements, on the scope of S13.3.

For the normalized inverse coefficient `b(g) = d ⟪x, π(g⁻¹) x⟫` of an irreducible discrete
series, `b = d · conj ⟪x, π(·) x⟫` on `⁰G`, by unitarity on `⁰G`. So the orbital integral of
`b` is `d` times the conjugate of that of the coefficient `⟪x, π(·) x⟫`, which this statement
makes vanish. The hypotheses are supplied as follows:
- square integrability by `IsDiscreteSeries`;
- unitarity on `K` by unitarity on `⁰G`;
- `dπ` and the `Z(𝔤_ℂ)`-finiteness by the Harish-Chandra module and the infinitesimal
  character of `DiscreteSeriesExistenceStatement`.
