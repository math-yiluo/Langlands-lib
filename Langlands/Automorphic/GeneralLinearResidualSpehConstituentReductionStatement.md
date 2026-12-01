# The local constituents of the residual spectrum of `GL_n` from its cuspidal support

The module `Langlands.Automorphic.GeneralLinearResidualSpehConstituentReductionStatement`
states the proposition `GeneralLinearResidualSpehConstituentReductionStatement.{uV}` in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It contains no proof.

## Statement

The proposition is the implication

```
GeneralLinearCanonicalSummandRealizationStatement →
  GeneralLinearResidualSpehCuspidalSupportStatement.{uV} →
    GeneralLinearResidualSpehConstituentStatement.{uV}
```

at one carrier universe `uV`. Its premises are:

- `GeneralLinearCanonicalSummandRealizationStatement`: every irreducible closed invariant
  subspace `P` of canonical `L²([GL_{r+1}])` is realized by an irreducible automorphic operator
  subquotient `Q` with zero denominator, through an injective class map `j` with dense range in
  `P` that intertwines the actions of `GL_{r+1}(F_v)` at the finite places (Getz–Hahn,
  Theorem 6.6.4).
- `GeneralLinearResidualSpehCuspidalSupportStatement.{uV}`: if `P` is noncuspidal, any such `Q`
  is a finite induced constituent (`Langlands.Global.IsFiniteInducedConstituent`) of the
  Speh twists `σ ‖det‖^{(m-1)/2}, …, σ ‖det‖^{(1-m)/2}` of a cuspidal `σ` of `GL_{d+1}`, with
  `m > 1` (Mœglin–Waldspurger).

The conclusion is the residual spectrum theorem at the unramified places,
`GeneralLinearResidualSpehConstituentStatement.{uV}`: `P` is a local constituent of the Speh
data `(σ, m)` at the unramified places (`IsResidualSpehLocalConstituent`).

## Why the implication holds

The conclusion asks, at almost every finite place `v`, for a spherical irreducible
subquotient `A` of the local induced representation with an injective intertwining map into the
restriction of `L²([GL_{r+1}])` to `GL_{r+1}(F_v)`, with values in `P`. The second premise gives
such an `A`, but with an injective intertwining map into the restriction of `Q`. Composing that
map with `j` turns it into a map into `L²`. The composite is injective, intertwines by the local
intertwining property of `j`, and takes values in the range of `j`, which lies in its closure
`P`. The same finite exceptional set, spherical vectors, and subquotient witnesses work for the
composite.

The sources of the two premises are given in the Markdown of
`GeneralLinearCanonicalSummandRealizationStatement` and of
`GeneralLinearResidualSpehCuspidalSupportStatement`. The source of the conclusion is given in
the Markdown of `GeneralLinearResidualSpehConstituentStatement`.
