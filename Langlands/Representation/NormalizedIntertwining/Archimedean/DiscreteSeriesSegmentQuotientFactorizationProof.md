# Factorization through the archimedean discrete series segment image

`discreteSeriesSegmentQuotientFactorization` proves
`DiscreteSeriesSegmentQuotientFactorizationStatement`, the square through `I(J, t)`
in Mœglin–Waldspurger, Lemma I.8 (i), for both ℝ and ℂ.
`NormalizedCocycleProof` supplies `normalizedCocycle`, and
`RestrictedCocycleReduction` restricts it to the parameter map via
`restrictedCocycle_of_normalizedCocycle`.
The one-field theorem `discreteSeriesSegmentQuotientFactorizationFor_of_restrictedCocycle`
uses the admissibility of the permuted discrete series blocks to apply the
compact-picture argument to this restricted cocycle.

## Proof

Write `P`, `R` and `A` for presentations of the operators for `w`, `σ` and
`σw`, respectively, and write `Q` for the presentation of `R` restricted via
the embedding `E(t)` of `I(J, t)`. At the chosen parameter `s`, compact
restriction composed with `E(s)` is injective. Choose a linear left inverse
and then take compact restriction in `I(J, s)` to obtain a chart map `L`.
Changing the exponents leaves the compact chart fixed. Since `E(t)` is
given by the same chart map for every `t`, `L` recovers the chart of any
vector from the chart of its image under `E(t)`.

Fix a source vector at `s` and transport it by change of exponents to vectors
`f_t`. Put `g(t) = P.chartNumerator t (compactRestriction f_t)`. On the
common nonvanishing locus of `P.den` and `R.den`, the assumed range equality
gives a lift `h_t` of `P.num(t) f_t` along `E(t)`, by scaling a lift of the
regular value by `P.den(t)`. Thus `L(g(t))` is the chart of `h_t`. Applying
the cleared cocycle to `f_t` and the cleared restriction identity to `h_t`
gives the equality

```text
A.den(t) • Q.num(t) h_t = (Q.den(t) * P.den(t)) • A.num(t) f_t
```

after cancellation of `R.den(t)`. On compact charts, replace the chart of
`h_t` by `L(g(t))` to express both sides for every `t`.

Each chart evaluation of those expressions is continuous. For the composition
involving `Q`, admissibility puts the range of `g` in a finite-dimensional
space of chart functions. Interpolation expresses `g(t)` as a finite linear
combination of fixed chart functions with differentiable coefficients given
by evaluations of `g(t)`. Applying `L` and then `Q.chartNumerator t` gives
a finite sum of products of differentiable functions at each evaluation.
The common nonvanishing locus is dense, so the cleared equality holds at
every chart evaluation at `s`.

If `E(s) h = P.value(s) f_s`, then `L(g(s))` is the chart of `P.den(s) • h`.
Injectivity of compact restriction recovers the cleared equality on induced
vectors. Cancelling the regular denominators of `P`, `Q` and `A` gives
`Q.value(s) h = A.value(s) f_s`. The argument allows `R.den(s)` to vanish.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. See §I.1 (1), printed p. 607, and
§I.8, printed pp. 633–634. The retained source is
`moeglin-waldspurger-1989-residual-spectrum` with SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)
