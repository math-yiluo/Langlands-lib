# A weighted integral of the reciprocal Weyl denominator

For a real reductive group `R` of inner type, fix Iwasawa coordinates `d`
and Haar measure `μ` on the norm-one group `H = ⁰G`. The assertion
`WeylDiscriminantWeightIntegrableStatement R` asks for a real `r ≥ 0` with

\[
  \int_H \Xi_d(x)(1+\sigma(x))^{-r}|D(x)|^{-1/2}\,d\mu(x)<\infty .
\]

Here `σ` is the Cartan length and `D` is the full Weyl discriminant of
`R`. The reciprocal is taken in the extended nonnegative reals. The first
factor is strictly positive, so finiteness also asserts that the singular
set in `H` is Haar null. The integral is over all components of `H`.

## Origin of the estimate

This isolates the geometric step described in
`TemperedCharacterWeightIntegrableStatement`. Harish-Chandra, *Discrete
series for semisimple Lie groups II* (1966), §17, Theorem 5, printed p. 32,
gives a uniform bound for a normalized orbital integral in the connected
acceptable setting. The passage to the scope here requires an extension of
that bound. Specifically one needs a fixed exponent `s` such that the
orbital integral of `Ξ (1 + σ)^{-s}`, multiplied by the square root of the
absolute discriminant, is bounded uniformly on the regular part of each
Cartan subgroup. This must include parameters outside the identity
component, with compatible quotient measures.

To see why such a bound is useful, apply Weyl integration on the regular
locus. The Jacobian `|D|` cancels the reciprocal square root down to the
normalizing factor `√|D|`. On a Cartan in compact and split coordinates
`h = k exp Y`, a lower bound `1 + σ(x h x⁻¹) ≥ c (1 + ‖Y‖)` with `c > 0`
allows the remaining exponent `r − s` to control the split integral.
An exponent greater than the split dimension makes that integral finite.
The argument requires a finite Cartan cover, the length bound and nullity
of the singular set as well as the uniform orbital estimate. This page
states the resulting integral bound without assuming those auxiliary
results in its signature.

The assertion concerns integration over the group. In particular it does
not require boundedness of the average of `|D(xk)|^{-1/2}` over `k` near
the identity. Harish-Chandra, *Two theorems on semi-simple Lie groups*
(1966), §18, pp. 110–111, uses in Lemma 35 a determinant on the quotient
by the centralizer of the split Cartan part. That quotient can be smaller
than the quotient by the Cartan algebra that gives the full discriminant.
