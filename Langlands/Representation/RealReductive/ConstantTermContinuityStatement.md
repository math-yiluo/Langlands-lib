# Continuity of the constant term of the `K`-conjugation average

Module `Langlands.Representation.RealReductive.ConstantTermContinuityStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`ConstantTermContinuityStatement`, and proves nothing.

## Setting

`R : RealReductiveGroup 𝔸 G` is any linear real reductive group of the Library (module
`Langlands.Representation.RealReductive.Basic`), with maximal compact subgroup `K`, zero group
`⁰G` and Schwartz space `𝒞(⁰G)` (`R.schwartzSpace d`, module
`Langlands.Representation.RealReductive.Schwartz`, for Iwasawa coordinates `d`). No further
hypothesis is made on `R`. `P : ParabolicPair R` is any parabolic pair with Langlands
decomposition `P = MAN`, and:

- `L = MA = P.leviGroup` is the Levi group (module
  `Langlands.Representation.RealReductive.LeviGroup`), with zero group `⁰L = M`, Lie algebra
  `Lie(⁰L) = P.leviGroup.zeroGroupLieAlgebra`, exponential `P.leviGroup.zeroGroupExp`,
  Schwartz space `𝒞(⁰L) = P.leviGroup.schwartzSpace dL` and seminorms
  `schwartzDerivativeSeminorm dL left right r`, for Iwasawa coordinates `dL` of `L`;
- `dN = μN` is a Haar measure of `N = P.nilradicalSubgroup`;
- `𝔞₀ = P.splitZeroPart = 𝔞 ∩ ⁰𝔤`, with `exp : 𝔞₀ → MA ∩ ⁰G` given by
  `P.splitZeroExp`, and `P.leviZeroToSlice : ⁰L → MA ∩ ⁰G` the inclusion (module
  `Langlands.Representation.RealReductive.ConstantTerm`);
- for `f : ⁰G → ℂ`, `φ_f = P.constantTerm μN (R.conjugationAverage f)` is the constant term
  `φ_f(m) = e^{−ρ(H(m))} ∫_N f̄(nm) dn` of the average `f̄(x) = ∫_K f(k x k⁻¹) dk`, a function
  on the Levi slice `MA ∩ ⁰G` (same module);
- for `k ∈ ℕ`, `w ∈ 𝔞₀^k` and `Y ∈ 𝔞₀`, `u_{f,k,w,Y}` is the function on `⁰L`
  `m ↦ iteratedFDeriv ℝ k (Y' ↦ φ_f(m · exp Y')) Y w`, the `k`-th derivative of `φ_f` in the
  `𝔞₀`-directions `w` at the point `m exp Y`. For `k = 0` it is the slice `m ↦ φ_f(m exp Y)`.

The vector spaces `Lie(⁰L)` and `𝔞₀` carry the norm induced by `moduleNormedRing` on `𝔸`
(module `Langlands.Representation.RealReductive.LieAlgebra`); in finite dimension smoothness
does not depend on the norm.

## Statement

`ConstantTermContinuityStatement` says: for all `𝔸, G, R, P, d, dL` and every Haar measure
`μN` of `N` (with a Borel σ-algebra on `N`),

- **(a)** for every `f ∈ 𝒞(⁰G)`, every `m ∈ ⁰L` and `Y ∈ 𝔞₀`, the function
  `(X, Y') ↦ φ_f(m exp X · exp Y')` on `Lie(⁰L) × 𝔞₀` is `C^∞` at `(0, Y)`: `φ_f` is smooth
  on the Levi slice;
- **(b)** for every `f ∈ 𝒞(⁰G)` and all `k, w, Y`, the function `u_{f,k,w,Y}` lies in
  `𝒞(⁰L)`;
- **(c)** for all `k`, `w`, words `left`, `right` in `Lie(⁰L)` and `r ≥ 0` there are `C ≥ 0`
  and finitely many words `left' i`, `right' i` in `Lie(⁰G)` and weights `s i` such that for
  every `f ∈ 𝒞(⁰G)` and every `Y ∈ 𝔞₀`

  `(1 + σ(exp Y))^r · ν^{⁰L}_{left, right, r}(u_{f,k,w,Y}) ≤ C · Σ_i ν^{⁰G}_{left' i, right' i, s i}(f)`,

  where `σ = R.cartanLength` and `ν` denotes `schwartzDerivativeSeminorm`, the weighted
  supremum `sup Ξ⁻¹ (1 + σ)^r |left · right · u|` with value `∞` when unbounded.

## Relation to the source

Harish-Chandra's theorem in the form of Wallach 1988, 7.2.1 (printed p. 231), concerns a real
reductive group `G` in Wallach's sense, a standard parabolic pair with Langlands decomposition
`P = ⁰M A N` and `M = ⁰M A`, and the constant term `f^P(m) = a^{−ρ} ∫_N f(nm) dn` for
`m = a · ⁰m`. Theorem (2) there: if `f ∈ 𝒞(G)` then `f^P ∈ 𝒞(M)`, and `f ↦ f^P` is continuous
from `𝒞(G)` to `𝒞(M)`. The statement here is this theorem for the group `⁰G`, whose
parabolic subgroup `P ∩ ⁰G` has Levi factor the Levi slice `MA ∩ ⁰G`, nilradical `N` and
split component `A₀ = exp 𝔞₀`. It is applied to the function `f̄` instead of `f`.

- *The Schwartz space of the Levi slice.* `MA ∩ ⁰G = ⁰L × A₀`, the factor `A₀` is central
  and isomorphic to the vector group `𝔞₀`, the spherical function of `MA ∩ ⁰G` does not
  depend on the `A₀`-coordinate, and its length function is, up to constants, `σ(m) + σ(a)`.
  A function on `⁰L × A₀` therefore lies in the Schwartz space of the Levi slice, with
  continuous dependence on `f`, when its derivatives in `Lie(⁰L)` and in `𝔞₀` satisfy the
  bounds (a)–(c). The Library's Schwartz spaces are defined on zero groups only, which is
  why the statement uses the slices `u_{f,k,w,Y}` on `⁰L = M` and the factor
  `(1 + σ(exp Y))^r` for the `A₀`-direction. The derivatives in `𝔞₀` are taken as Fréchet
  derivatives in `Y`; since `A₀` is central, they are the invariant derivatives along `𝔞₀`.
- *The average over `K`.* The function `f̄` lies in `𝒞(⁰G)` when `f` does, with seminorms
  bounded by finitely many seminorms of `f`: conjugation by `k ∈ K` preserves `Ξ` and `σ`
  and transforms invariant derivatives by `Ad(k)`, which is bounded on the compact group `K`.
  The statement records the composite `f ↦ (f̄)^P`, which is the function that the reduction of
  the invariant integral of a θ-stable Cartan subgroup `H = TA` to the Levi factor uses
  (Wallach 1988, 7.4.8–7.4.10, printed pp. 248–250; the route of S14.3 in the design note
  `notes/representation/real-reductive-groups-design.md`). There the functions
  `u_Y = u_{f,0,·,Y}` are the functions `u_a`, `a = exp Y`.
- *Normalization.* `P.constantTerm` uses `e^{−ρ(H(m))} ∫_N f(nm) dn`, which is Wallach's
  `a^{−ρ} ∫_N f(nm) dn`. The Haar measure `μN` is arbitrary; changing it multiplies `φ_f` by a
  positive constant, which `C` absorbs.

The module states the proposition and does not prove it.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 7.2.1, Theorem (1)–(2),
  printed p. 231 (convergence of the constant term and continuity from `𝒞(G)` to `𝒞(M)`);
  7.4.4 (1), printed p. 245 (the average over `K`-conjugation); 7.4.8–7.4.10, printed
  pp. 248–250 (the use of `(f̄)^P` in the reduction of the invariant integral).
