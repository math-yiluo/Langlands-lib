# Lowest compact type of a Harris discrete-series summand

`Langlands.RealReductive.Bridge.harrisDiscreteSeriesLowestKType` proves
`HarrisDiscreteSeriesLowestKTypeStatement D C coeff` at universes `u, v, w, a, h`.
For each irreducible compact- and Lie-stable submodule of the finite part of a
packet member, it gives an integral grading `c` with distinct entries at each
place. For every highest weight vector of the dual coefficient for this grading,
write `ν` for its weight. The compact highest weight space of weight
`ν + harrisPositiveNoncompactRootSum C.distinguished c` has complex dimension one.
Every compact highest weight differs from this weight by a sum of roots
`e_a − e_b` with natural coefficients, supported where `c i b < c i a` at place `i`.

## Proof

The proof builds the two inputs to `harrisDiscreteSeriesLowestKType_of_general`
for `clozelNoncompactUnitary n`, the group at the distinguished place. The group
and its ambient algebra are in `Type`, while the Hilbert space universe stays `h`.

1. `integralBlattnerConstructionReduction` combines the compact Cartan fundamental
   series, the unitary coinvariant bound and Jacquet weight translation to give
   the integral Blattner construction `hBuild`.
2. On the derived group of the zero subgroup, the two semisimple reductions use
   `hBuild`, the integral Cartan cover, descent of the Blattner model and square
   integrability from the strict coinvariant bound. Both use the Blattner Cartan
   trace, the compact Cartan formula orbit, discrete elliptic orthogonality and
   regularity of the discrete-series character. For parametrization, `hParam`
   also uses cuspidality of discrete coefficients and the regular moment obtained
   from `cuspidalIdentityLimit`. For the lowest compact type, `hLowest` uses
   `blattnerBottomWeight`.
3. `discreteSeriesParametrizationReduction` applies `hParam` using the compact
   centre and derived group product and the compact Cartan exponential theorem.
   `discreteSeriesLowestKTypeReduction` then uses this parametrization, `hLowest`
   and the same product theorem.
4. `harrisDiscreteSeriesLowestKType_of_general` specializes these results to
   the distinguished matrix factor, includes the compact factors at the other
   places and transports the matrix result to the original Harris summand.
   In the grading of the parameter, the dual coefficient weight satisfies
   `λ = ν + ρ`. Thus the lowest compact highest weight `λ + ρ − 2ρ_k` becomes
   `ν + 2ρ_n`. Only the distinguished factor contributes noncompact roots.

## Sources

The lowest compact type and the positive-root bound are the specialization of
A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), Chapter II,
Proposition 5.2, pp. 40–41. See also II.5.1 and the weight comparison in II.5.3(b).
For the discrete-series parametrization see Harish-Chandra, *Discrete Series for
Semisimple Lie Groups II. Explicit Determination of the Characters*, Acta Math.
116 (1966), Theorem 16, p. 96.
