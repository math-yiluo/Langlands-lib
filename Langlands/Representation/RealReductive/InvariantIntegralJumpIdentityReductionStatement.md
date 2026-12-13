# Reduction of the jump identity to rank-one profiles

`Langlands.RealReductive.InvariantIntegralJumpIdentityReductionStatement`
states the implication from four inputs to the full
`InvariantIntegralJumpIdentityStatement` with both universe levels unchanged.
The rank-one profile uses only the universe of the ambient algebra.

1. `SemiregularOrbitalDescentStatement` gives simultaneous local formulas on
   the two Cartans for compactly supported Schwartz functions, with a
   nonzero relative constant independent of the test.
2. `RankOneOrbitalProfileStatement` describes these model integrals by two
   profiles of any prescribed finite differentiability.
3. `InvariantIntegralRegularityStatement` supplies convergence, smooth
   extensions and uniform derivative bounds.
4. `SchwartzCompactApproximationStatement` supplies compact approximations
   converging in every mixed seminorm.

## Reason for the implication

Write `a(Y) = Im α(Y)`. Pull back to the product of the original Cartan
Lie algebra in `⁰𝔤` with a real line, using `Y − a(Y)T + tT` and `κY + tV'`
in the lifted exponential charts. The first operator for a letter `Z` is
the derivative along `(Z,a(Z))`. The second is the derivative along
`(Z,0)` plus `i a(Z)` times that along `(0,1)`.

For compact tests the two profiles give the positive minus negative
branch difference `B(Y,t²)` and the scaled split germ `B(Y,−t²)`.
The latter agrees with the scaled smooth extension by continuity.
Differentiation with the respective operators preserves pairs of the form

`D(Y,t²) + t E(Y,t²)` and `D(Y,−t²) − i t E(Y,−t²)`.

Indeed the new even and odd coefficients at squared parameter `s` are
`∂_Z D + a(Z)(E + 2s ∂_s E)` and `∂_Z E + 2a(Z) ∂_s D` respectively.
At `t = 0` both members of the pair agree. Taking the initial order at
least the word length gives the jump with the same constant for all words.

For general Schwartz functions, apply the uniform derivative estimates at
weight zero to differences with compact approximants. On the first Cartan
they bound the errors up to the wall on both sides, hence also the errors
of the given limits. On the split side only finitely many ordinary words
occur after expanding each transformed word. The errors tend to zero by
compact approximation. This is an internal reduction and the module only
states it. The normalization is explained in the pages of the jump
identity and the two local inputs.
