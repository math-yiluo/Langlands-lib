# From finite-place geometric comparison to the proper terms

The theorem `adelicInduction` proves `AdelicInduction.Statement`.
At each finite place in \(V\), it applies `PadicInduction.Statement`
with `SourceStabilityLaws` to restrict both geometric hypotheses of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, p. 1225, to regular inputs. One hypothesis concerns all
pairs inside a proper ambient Levi. The other concerns strict
enlargements of the fixed Levi.

For the spectral intervals, `readInterval` uses the first hypothesis
on its original domain. `ReadsRows` supplies the proper ambient Levi,
the lower Levi and comparison data in the specified domain `P`. The regular
representative gives an evaluation distribution in `regularGeom` and
hence in `sourceGeom` by `SourceStabilityLaws`. The same laws convert
the measured comparison on this distribution into equality of linear
forms. Precomposition by the common test isomorphism gives precisely
the two forms indexed by the regular row of the interval.

At a finite place outside \(V\), `FiniteRows` rules out any interval
index. At an infinite place `InfiniteRows` supplies the comparison.
Together with `readInterval` these cases give `H.GeometricInduction`.
Independently, the coefficient equalities in `Hypotheses` give X.5.10
(p. 1218) at every allowed label of each proper Levi. The parameter of
the full family is `false` by definition, both for the expansion and for
each Levi, so these equalities give `T.SpectralInduction`.

The final implication assumes the weighted transfer step of X.4.9,
pp. 1200–1202. Applying it to `H.GeometricInduction` gives
`T.LocalComparison`. The proof then applies the supplied
`AdelicProperComparisonStatement` with `TripletDescentStatement`
(VI.6.5, pp. 709–710) and selects the spectral induction case.
It retains summability of `ordinary` at every proper Levi and the
equality of the proper terms used in X.5.11, p. 1219,
\[
  T_{\mathrm{inv}} = \sum_{j\in B.E(V)} B.\mathrm{weight}(j)\,
     T_{\mathrm{endo}}(j).
\]
`T.invariant` already includes the inverse relative Weyl orders.
The discrete terms lie outside this equality.
