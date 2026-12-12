# Reduction of the continuity of the constant term

Module `Langlands.Representation.RealReductive.ConstantTermContinuityReductionStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`ConstantTermContinuityReductionStatement`, and proves nothing.

## Statement

`ConstantTermContinuityReductionStatement.{u, v}` is the implication

`ConjugationAverageSchwartzStatement.{u, v} → ConstantTermXiEstimateStatement.{u, v} →
ConstantTermContinuityStatement.{u, v}`

between three propositions of the Library, all quantified over every linear real reductive group
`R : RealReductiveGroup 𝔸 G` with `𝔸 : Type u` and `G : Type v`:

- `ConjugationAverageSchwartzStatement` (module
  `Langlands.Representation.RealReductive.ConjugationAverageSchwartzStatement`): the average
  `f̄(x) = ∫_K f(k x k⁻¹) dk` maps the Schwartz space `𝒞(⁰G)` continuously into itself;
- `ConstantTermXiEstimateStatement` (module
  `Langlands.Representation.RealReductive.ConstantTermXiEstimateStatement`): Harish-Chandra's
  estimate `e^{−ρ(Y)} ∫_N Ξ(n m exp Y) (1 + σ)^{−s} dn ≤ C Ξ_L(m) (1 + σ_L(m))^{−r}
  (1 + σ(exp Y))^{−r}` for every parabolic pair;
- `ConstantTermContinuityStatement` (module
  `Langlands.Representation.RealReductive.ConstantTermContinuityStatement`): the constant term
  `φ_f = P.constantTerm μN f̄` is smooth on the Levi slice, its `𝔞₀`-derivatives restricted to
  `⁰L` lie in `𝒞(⁰L)`, and their seminorms, weighted by `(1 + σ(exp Y))^r`, are bounded by
  finitely many seminorms of `f`.

Because the universe parameters are shared, each premise is used only for groups in the same
universes as the conclusion.

## Relation to the source

This is the route of Wallach 1988, proof of 7.2.1 (printed pp. 231–233), applied to `f̄`. The
first premise puts `f̄` in `𝒞(⁰G)` with seminorms controlled by those of `f`, so it suffices to
treat a Schwartz function `F = f̄`. For such `F` and a seminorm `ν(F) < ∞`,
`|F| ≤ ν(F) Ξ (1 + σ)^{−s}`, and the second premise bounds `e^{−ρ(Y)} ∫_N |F(n m exp Y)| dn` by
`ν(F) C Ξ_L(m) (1 + σ_L(m))^{−r} (1 + σ(exp Y))^{−r}`. The derivatives of the constant term are
constant terms of derivatives of `F`: a right derivative along `Lie(⁰L)` commutes with the
integral over `N`, a left derivative along `Lie(⁰L)` passes through it because `⁰L` normalizes
`N` and preserves its Haar measure, and the derivative in a direction `w ∈ 𝔞₀` of
`Y ↦ e^{−ρ(Y)} ∫_N F(n m exp Y) dn` is the same expression for the function `(R_w − ρ(w)) F`,
`R_w` the right derivative along `w`. Applying the estimate
to each derivative gives the smoothness and the seminorm bounds of the conclusion.

The module states the proposition and does not prove it.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 7.2.1 and its proof, printed
  pp. 231–233; 7.4.4 (1), printed p. 245.
- Harish-Chandra, *Harmonic analysis on real reductive groups I. The theory of the constant
  term*, J. Funct. Anal. 19 (1975), 104–204: §10, Lemma 2, printed p. 130.
