# Weighted integrability from the basic inequality and the Weyl denominator

`Langlands.RealReductive.RealReductiveGroup.temperedCharacterWeightComparison`
proves `TemperedCharacterWeightComparisonStatement`. It is conditional on the
weighted integral of the reciprocal Weyl denominator for `R` and the basic
inequality on its norm-one reductive group. The geometric estimate is motivated
by Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
Theorem 5, printed p. 32. The character bound has the form of
Wallach, *Real Reductive Groups I* (1988), Corollary 8.6.3, printed p. 322.
The two hypotheses include the scope needed for groups of inner type.

## Restriction to the norm-one group

Write `H = ⁰G` and give it the reductive structure `R.zeroReductive hI`.
Its own norm-one group is all of `H`. The proof transports Haar measure
through `fullSliceEquiv` and restricts the representation to `H`.
`compactCentreTempered` transfers temperedness and the scalar action of the
split component ensures irreducibility on restriction. This action also
implies continuity of the split character because the representation space
is nonzero.

For each test function on `H` with trivial split character,
`existsUnique_restrict_eq` gives an ambient test function with the prescribed
split character. Pulling back the character integral by the subtype embedding
and applying `hasTraceOn_restrict_iff` transfers the trace identity. The same
embedding transfers integrability against test functions. Continuity on the
regular locus follows from agreement of regularity. These are precisely the
three parts of `isRegularCharacterFunction_restrict_zeroGroup`.

In `cartanLength_zeroReductive` a Cartan decomposition in `H` gives one
in `G` with the same Lie algebra vector under the inclusion. Evaluating
both lengths gives equality. Together with `weylDiscriminant_zeroReductive`,
this turns the basic inequality on `H` into

\[
  \sqrt{|D(x)|}\,|\Theta(x)|\le C(1+\sigma(x))^b
\]

at each regular point of `H`, with `C,b ≥ 0` and ambient `D,σ`.

## Comparison on the regular locus

Take `r ≥ 0` from `WeylDiscriminantWeightIntegrableStatement`. Put
\(w_r=\Xi(1+\sigma)^{-r}\) and \(F=w_r |D|^{-1/2}\), using the extended
nonnegative reals for `F`. The polynomial formula for the discriminant
has nonvanishing denominator, so `D` is continuous. The function `F` is
measurable even at zeros of `D`, where it is infinite.

The geometric hypothesis gives a finite integral of `F` on `H`.

Since `w_r` is strictly positive, finiteness of `F` almost everywhere
implies regularity almost everywhere. Continuity of `Θ` on the open regular
set now gives almost-everywhere strong measurability on `H`. On that set
`norm_le_discrWeight` multiplies the basic inequality by
\(w_{r+b}/\sqrt{|D|}\) and uses
\((1+\sigma)^b(1+\sigma)^{-(r+b)}=(1+\sigma)^{-r}\).
Thus the norm of the desired product at exponent `r+b` is bounded almost
everywhere by `C` times the integrable real projection of `F`. This yields
integrability by `Integrable.mono'`.
