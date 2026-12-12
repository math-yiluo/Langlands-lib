# Harish-Chandra's estimate of the spherical function along the nilradical

Module `Langlands.Representation.RealReductive.ConstantTermXiEstimateStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`ConstantTermXiEstimateStatement`, and proves nothing.

## Setting

`R : RealReductiveGroup 𝔸 G` is any linear real reductive group of the Library (module
`Langlands.Representation.RealReductive.Basic`), with no further hypothesis. `P : ParabolicPair R`
is any parabolic pair with Langlands decomposition `P = MAN`, and:

- `L = MA = P.leviGroup` is the Levi group (module
  `Langlands.Representation.RealReductive.LeviGroup`), with zero group `⁰L = M`
  (`P.leviGroup.zeroGroup`, whose elements are coerced to `P.leviSubgroup` and then to `G`);
- `N = P.nilradicalSubgroup` carries a Borel σ-algebra and an arbitrary Haar measure `μN`;
- `𝔞₀ = P.splitZeroPart = 𝔞 ∩ ⁰𝔤`, with exponential `P.splitZeroExp : 𝔞₀ → MA ∩ ⁰G`, and
  `ρ = P.rho` is the half sum of the roots of `𝔞` on `𝔫` (module
  `Langlands.Representation.RealReductive.ConstantTerm`);
- `Ξ = sphericalXi d` and `σ = R.cartanLength` are Harish-Chandra's spherical function and the
  length function of `G`, for Iwasawa coordinates `d` of `R`; `Ξ_L = sphericalXi dL` and
  `σ_L = P.leviGroup.cartanLength` are those of `L`, for Iwasawa coordinates `dL` of `L`
  (module `Langlands.Representation.RealReductive.SphericalFunction`).

## Statement

`ConstantTermXiEstimateStatement` says: for all `𝔸, G, R, P, d, dL, μN` and every `r ≥ 0` there
are real numbers `s` and `C` such that for every `m ∈ ⁰L` and `Y ∈ 𝔞₀`, writing
`x = m exp Y`,

- the function `n ↦ Ξ(n x) (1 + σ(n x))^{−s}` is integrable on `N` for `μN`, and
- `e^{−ρ(Y)} ∫_N Ξ(n x) (1 + σ(n x))^{−s} dn ≤ C Ξ_L(m) (1 + σ_L(m))^{−r} (1 + σ(exp Y))^{−r}`.

The left side is the constant term `ParabolicPair.constantTerm` of the function
`Ξ (1 + σ)^{−s}` at the point `m exp Y` of the Levi slice, apart from the restriction of that
function to `⁰G`. The estimate is the majorant through which the constant term of a Schwartz
function is shown to converge and to be a Schwartz function on the Levi slice.

## Relation to the source

Harish-Chandra 1975, §10, Lemma 2 (printed p. 130; proved in §31) states, for a parabolic
subgroup `P = MAN` of `G` and `r > r' > 0`, with `d > 0` the exponent of Lemma 1 (2) there
(`Ξ(a) ≤ c e^{−ρ(log a)} (1 + σ(a))^d` on the closed positive chamber):

`e^{ρ(log a)} ∫_N (1 + σ(m a n))^{−(r + 2d)} Ξ(m a n) dn ≤ c (1 + σ(m a))^{−r'} Ξ_M(m)`

for `m ∈ M`, `a ∈ A`, where `Ξ_M` is the function `Ξ` of `M` and its maximal compact subgroup
`K_M = K ∩ M`. The statement here is this lemma in the order `n m a` used by the constant
term, for `a = exp Y` with `Y ∈ 𝔞₀`:

- *Order of the factors.* The change of variables `n = m a n' (m a)⁻¹` on `N` has Jacobian
  `e^{2ρ(log a)}` and turns `∫_N F(n m a) dn` into `e^{2ρ(log a)} ∫_N F(m a n') dn'`; hence
  `e^{−ρ(Y)} ∫_N F(n m exp Y) dn = e^{ρ(Y)} ∫_N F(m exp Y · n') dn'`, which for
  `F = Ξ (1 + σ)^{−s}` is the left side of the lemma at `a = exp Y`.
- *Separated weights.* By Harish-Chandra 1975, §10, Lemma 1 (6), `σ(m a) ≥ max(σ(m), σ(a))`,
  so `(1 + σ(m a))^{−2r} ≤ (1 + σ(m))^{−r} (1 + σ(a))^{−r}`; the weight `(1 + σ_L(m))^{−r}`
  differs from `(1 + σ(m))^{−r}` by a bounded factor, since the length functions of `L` and of
  `G` are comparable on `L`.
- *Coordinates.* `Ξ_M` on `M = ⁰L` is the spherical function of `L` restricted to `⁰L`; the
  spherical functions and length functions for different Iwasawa coordinates and different
  norms are comparable up to constants, and a different Haar measure `μN` multiplies the integral
  by a positive constant. All these constants are absorbed into `C` and `s`.

Wallach 1988 uses the same estimate in the proof of 7.2.1 (printed pp. 231–233) to show that the
integral defining the constant term of a Schwartz function converges absolutely and that the
constant term is a Schwartz function on `M`.

The module states the proposition and does not prove it.

## Sources

- Harish-Chandra, *Harmonic analysis on real reductive groups I. The theory of the constant
  term*, J. Funct. Anal. 19 (1975), 104–204: §10, Lemma 1 (3), (6) and Lemma 2, printed p. 130;
  proof of Lemma 2 in §31.
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 7.2.1 and its proof, printed
  pp. 231–233.
