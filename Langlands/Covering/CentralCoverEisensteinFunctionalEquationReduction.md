# Functional equation from comparison on a regular region of the cover

`Langlands.Covering.CentralCoverEisensteinFunctionalEquationReduction` reduces
`CoverEisensteinFunctionalEquationStatement` to a comparison between the continued source
series and the convergent target series. The parabolic, Weyl conjugation, and covering data
are those of the target statement. The two sides are functions on the finite central covering
`π : E → G(𝔸)` with rational lift `σ` and the unipotent lifts `jU` and `jV`.

## Regular comparison

`CoverEisensteinFunctionalEquationRegularComparisonStatement` takes the source continuation
`EP` with common scalar holomorphy domain `DP` and a finite expansion of the intertwining
integral in cover automorphic functions `ψ i` with meromorphic coefficients `coeff i` on
`D`. The agreements with the original series and integral hold at sufficiently regular
source parameters, as in the target statement.

For every real threshold `R`, the comparison asks for a linear coordinate system `e` and a
nonempty open set `O` in those coordinates. For `s ∈ O`, the Weyl-transformed parameter
`w(e s) = weylParameter l c π' (e s)` is `R`-regular for the target parabolic `Q`. At each
`g ∈ E`, the value `EP (e s) g` equals the sum of the values of the target series
`eisensteinSeries hK' π σ (ψ i) (w(e s)) g` weighted by `coeff i (e s)`.

The statement is the covering analogue of
`Langlands.Global.EisensteinFunctionalEquationRegularComparisonStatement`. It expresses the
comparison in the proof of Bernstein–Lapid Theorem 2.3 (4) in §8.6, where the families are
identified at parameters that are sufficiently regular for the target parabolic.

## Proof of the reduction

`coverEisensteinFunctionalEquationRegularComparisonReduction` proves
`CoverEisensteinFunctionalEquationRegularComparisonReductionStatement`. Given the target
continuations `EQ i`, take `R` to be the sum of the nonnegative parts of their finitely
many convergence thresholds. Each threshold is at most `R`, so on `O` the original target
series can be replaced by `EQ i`. The proof obtains a linear equivalence of the parameter
spaces from `exists_weylParameter_linearEquiv` and uses its equality with `weylParameter`.
For each `g ∈ E`, `scalarMeromorphicSumIdentity` propagates the equality on `O` to
`λ ∈ DP ∩ D` with `wλ ∈ DQ`.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), pp. 187–234. Theorem 2.3 (4), p. 191, and its proof
  in §8.6, pp. 225–226.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
  I.1.1 and I.1.3, for the finite central coverings and their splittings.
