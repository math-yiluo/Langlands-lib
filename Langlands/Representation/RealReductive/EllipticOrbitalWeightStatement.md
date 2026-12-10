# Conjugation integrals on the elliptic regular set

Module `Langlands.Representation.RealReductive.EllipticOrbitalWeightStatement`. It states
`Langlands.RealReductive.EllipticOrbitalWeightStatement` and does not prove it.

## Statement

Let `R` be a real reductive group of inner type with `⁰G = R.zeroGroup`, let `dI` be a
choice of Iwasawa coordinates, and let `μ` be a Haar measure on `⁰G`. Write
`Ξ = RealReductiveGroup.sphericalXi dI`, `σ = R.cartanLength`, and
`w_r(g) = Ξ(g)(1 + σ(g))^{-r}` on `⁰G`. Let `V` be the set of `y ∈ ⁰G` that are elliptic
regular (`R.IsEllipticRegular`: regular, with compact centralizer in `⁰G`). Then:

1. there is `r ≥ 0` such that `x ↦ w_r(x⁻¹ y x)` is `μ`-integrable on `⁰G` for every
   `y ∈ V`, and for every compact `C ⊆ V` the integrals `∫ w_r(x⁻¹ y x) dμ(x)`, `y ∈ C`, are
   bounded;
2. for every continuous `f : ⁰G → ℂ` whose order-zero seminorms
   `ν_s(f) = sup |f| Ξ⁻¹ (1 + σ)^s` (`HarishChandraSchwartz.nu`) are finite for all
   `s ≥ 0`, the function `y ↦ ∫ f(x⁻¹ y x) dμ(x)` is continuous on `V`.

## Sources and provenance

Provenance: derived. No source states either part on the scope of the statement. The
statement is the assertion for the groups `⁰G` of all real reductive groups of inner type,
and for part 2 for all continuous functions with finite order-zero seminorms; the passage
from the settings of the sources below to that scope is part of what it asserts. This file
does not carry out that passage; it is sketched below with locators.

### What the sources prove, and in which setting

Harish-Chandra, *Harmonic analysis on real reductive groups I. The theory of the constant
term*, J. Funct. Anal. 19 (1975) (the primary source).
- His class of groups is defined in §3, pp. 105–106: `𝔤` is reductive with `Ad(G)` in the
  connected complex adjoint group of `𝔤_ℂ`; the analytic subgroup of `[𝔤, 𝔤]` has finite
  centre; `[G : G⁰] < ∞`. A real reductive group `G` of inner type satisfies these
  conditions (the first is the inner-type condition; the analytic subgroup of `[𝔤, 𝔤]` is
  a connected semisimple linear group; `G` is open in the real points of an algebraic
  group, which have finitely many components by Whitney's theorem), and then so does `⁰G`
  by the Corollary of Lemma 3 in §3, p. 107.
- §3, Lemma 4, pp. 107–108. If `rank 𝔤 = rank 𝔨` and `B` is the Cartan subgroup of a
  Cartan subalgebra of `𝔨`, then `B = Z B⁰ ⊆ K`, where `Z` is the centralizer of `𝔤` in `G`.
- §17, p. 145. For a `θ`-stable Cartan subgroup `A` with split part `A_R` and a Schwartz
  function `f`, `′F_f(a) = ′Δ_I(a) Δ_+(a) ∫_{G/A_R} f(a^x) dx*` at the regular points `a`
  of `A`; the integral is well defined "since `G = K G⁰`", by the 1966 Theorem 5. Theorem 1,
  p. 145: `f ↦ ′F_f` is a continuous map from the Schwartz space `𝒞(G)` to `𝒞(A'(I))`. For
  a compact Cartan subgroup `B`, `B_R` is trivial, the integral is over `G` itself, and the
  assertion is "obvious from [the 1966 Theorem 5] if we recall that `B ⊂ K`" (p. 146).
- So the 1975 text proves, on his class, the convergence and the continuity of the orbital
  integrals of Schwartz functions along the regular set of a compact Cartan subgroup. On the
  regular set the factor `′Δ_I Δ_+` does not vanish, so dividing by it gives the continuity
  of `b ↦ ∫_G f(x⁻¹ b x) dx` there.

Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966) (the
secondary source). The group `G` there is the connected reductive group of §7 (p. 15), and
§17 assumes moreover that `G` is acceptable. For a Cartan subgroup `A`, `A₀` is the centre
of `A` (open in `A`), and `G* = G/A₀`, with `x ↦ x*` the projection (p. 110, the notation of
§17).
- Theorem 5, p. 32. With `r₀` the number of §16,
  `sup_{a ∈ A'} |Δ(a)| ∫_{G*} Ξ(a^{x*})(1 + σ(a^{x*}))^{-r₀} dx* < ∞`. The proof (p. 32) is
  a weighted estimate by nature. For a nonnegative function `φ` it writes the integral of
  `φ(a^{x*})` as the supremum of the integrals of compactly supported `f ≤ φ`, and applies
  Theorem 4.
- Lemma 26, pp. 35–36, and Lemma 27, p. 37. The map `f ↦ F_f`, with
  `F_f(a) = ε_R(a) Δ(a) ∫_{G*} f(a^{x*}) dx*`, extends from `C_c^∞(G)` to a continuous map
  from the Schwartz space `C(G)` to `C(A'(I))`. For `f ∈ C(G)` the integral is well defined
  by Theorem 5.
- p. 33. Let `γ` be semisimple, `G_γ` its full centralizer and `A` a Cartan subgroup
  containing `γ`. The invariant measure on `G* = G/A₀` is decomposed over `G/G_γ` with fibre
  `G_γ/A₀`: the measure `dy*` on `G_γ/A₀` is normalized so that `dx* = dẋ dy*`. A
  neighbourhood `U` of `γ` in its Cartan subgroup is chosen with the following property:
  for every compact `Ω ⊆ G` there is a compact `C` with `x U x⁻¹ ∩ Ω = ∅` unless
  `x ∈ C G_γ`. This is Theorem 1 of Harish-Chandra, *A formula for semisimple Lie groups*,
  Amer. J. Math. 79 (1957), 733–760, cited there as [4 (i)].

### The transfer to the scope of the statement (sketch)

**Part 1.**
- Let `y ∈ V`. Its fixed space in `𝔤` is a Cartan subalgebra `𝔟` (as `y` is regular), and
  `𝔟 ⊆ 𝔨` after conjugation, since the centralizer of `y` is compact. So `y` lies in the
  compact Cartan subgroup `B` of `𝔟`, and by the 1975 §3, Lemma 4, `y = z b` with `z ∈ Z`
  and `b ∈ B⁰`, all in `K`. As `Ad(z) = 1`, `Ad(y) = Ad(b)` and `b` is regular.
- Write `x ∈ ⁰G` as `x = h k` with `h` in the identity component `(⁰G)⁰` and `k` in a
  finite set of representatives in `K` of the components. Since `z` centralizes `(⁰G)⁰` and
  lies in `K`, and `Ξ` and `σ` are bi-`K`-invariant, `w_r(x⁻¹ y x) = w_r(h⁻¹ b h)`. So the
  integral over `⁰G` is a finite sum of integrals over `(⁰G)⁰` of the weight at the
  conjugates of `b`.
- On `(⁰G)⁰` the restrictions of `Ξ` and `σ` are the spherical function and a Cartan
  length of the connected group (any two Euclidean norms on `𝔭` give comparable lengths,
  which changes `w_r` by a bounded factor). Acceptability, assumed in the 1966 §17, is
  obtained by passing to a finite covering group, to which `Ξ`, `σ` and the integral pull
  back. The 1966 Theorem 5, with the finite mass of the compact group `B₀`, then bounds
  `∫ w_{r₀}(h⁻¹ b h) dh` by a constant times `|Δ(b)|⁻¹`.
- The exponent `r₀` of §16 depends only on the group, and there are finitely many
  conjugacy classes of Cartan subgroups, so one `r` serves for all `y ∈ V`. On a compact
  subset of `V` the discriminant is bounded away from zero, which gives the local bound.

**Part 2.** Here the statement asks less of `f` than the sources: continuity and the
order-zero estimates only, not membership in the Schwartz space.
- *Smooth compactly supported functions.* For `f ∈ C_c^∞(⁰G)`, the 1975 §17, Theorem 1,
  applied to `⁰G`, divided by the nonvanishing factor `′Δ_I Δ_+`, gives the continuity of
  `b ↦ ∫ f(x⁻¹ b x) dx` on the regular set of each compact Cartan subgroup `B`. The
  conjugation integral is invariant under conjugation, and every point of `V` is a conjugate
  `g b g⁻¹` of such a regular `b`, with `(g, b) ↦ g b g⁻¹` open near each point; so it is
  continuous on `V`.
- *Continuous compactly supported functions.* Approximate `f` uniformly by smooth
  functions supported in one compact set `Ω`. On `Ω` the weight `w_r` has a positive
  minimum `m`, so an error `ε` on `Ω` is at most `(ε/m) w_r`, and the local bound of part 1
  makes the conjugation integrals converge uniformly on compact subsets of `V`.
- *Truncation.* Cut-offs equal to `1` on `{σ ≤ n}` give truncations `f(1 − φ_n)` with
  `ν_r(f(1 − φ_n)) ≤ ν_{r+1}(f)/(1 + n)`. By the bound of part 1, the conjugation integrals
  of the truncated functions `f φ_n` converge to those of `f` uniformly on compact subsets
  of `V`. A locally uniform limit of continuous functions is continuous.
- The secondary route for the compactly supported case is the support property of the 1966
  p. 33 (with the 1957 Theorem 1) and dominated convergence; it is written there for
  connected semisimple groups.

The Lean statement integrates over the whole group `⁰G`, not over a coset space; at an
elliptic regular point this agrees with the 1975 formulation, where `B_R` is trivial. The
order-zero form is the one its use needs: the discrete series coefficients in S13.3 are
bounded by the order-zero seminorms (`DiscreteSeriesCoefficientDecayStatement`).

## Relation to the design note and to other statements

- In the design note `notes/representation/real-reductive-groups-design.md`, the route of
  item S13.3 (b), `DiscreteSeriesCoefficientOrbitalStatement`, gives the local uniformity
  "from Theorem 5, p. 32, and Lemma 26, pp. 35–36". This statement is that input, in the
  form the route uses.
  - Part 1, with the bound of a coefficient by `ν_r` times `w_r`, gives the absolute
    convergence and the local bounds of S13.3 (b).
  - Part 2, applied to the coefficient, gives the continuity in S13.3 (b).
- Item S14.3 (a), `InvariantIntegralRegularityStatement`, states absolute convergence,
  smooth extension and Schwartz bounds of the invariant integral of a function of
  `R.schwartzSpace`. It is stated on groups with connected real points, along the regular
  points of a Cartan subgroup. Neither statement implies the other as stated:
  - S14.3 (a) is about Schwartz functions, with all derivative seminorms. This statement is
    about the weight `w_r` and about functions with order-zero estimates only, on every
    group of inner type, and it uses conjugation integrals over `⁰G` at elliptic regular
    points.
  - On a group with connected real points, S14.3 (a) gives the continuity of part 2 for
    functions of the Schwartz space. It does not give it for the functions with
    order-zero estimates that S13.3 needs.
