# Levi change of variables on the intertwining quotient

Let \(D=(N_Q\cap wN_Pw^{-1})\backslash N_Q\). For any Borel measure
\(\mu\) on \(D\) finite on compact sets and invariant under all right
translations by \(N_Q\), `measureLaw_of_right` proves `MeasureLaw μ`.
In particular, for \(m\) in the zero Levi of \(Q\), \(X\) in its split
Lie algebra and \(z=m\exp X\), `map_quotientConj` gives
\[
  ([n]\mapsto [znz^{-1}])_*\mu
    = \exp(\rho_P(w.\mathrm{split}(X))-\rho_Q(X))\,\mu.
\]
The proof also allows the zero measure.

## Identification of the group and the action

`complementUnitsEquiv` restricts the linear realization of \(G\) to
the complementary subgroup \(C=N_Q\cap wN_{\bar P}w^{-1}\). This is a
topological embedding onto `reverseUnits`. Surjectivity follows by
lifting a unit from the target contraction subgroup and applying the
two membership tests for `reverseUnits`.

The homeomorphism `inversionChart` first takes the unique complementary
representative and inverts it, then applies this group isomorphism.
If \(n=ab\) with \(a\) in the intersection defining the quotient and
\(b\in C\), the chart sends \([n]\) to the linear image of \(b^{-1}\).
`quotientConj` transports `reverseConj` back through the chart.
`quotientConj_mk` verifies its value on every representative by applying
`exists_radical_factors` and conjugating both factors. The two factors
remain in their respective subgroups since \(w^{-1}zw\) lies in the
source Levi.

## Transport of Haar measure

For nonzero \(\mu\), `haar_invertedSection` turns right invariance into
left Haar invariance on \(C\). Its image under `complementUnitsEquiv`
is therefore Haar on `reverseUnits`. The Haar character in
`ArchimedeanInversionUnits` multiplies the pushforward back to the
original measure. Inverting this positive scalar gives the displayed
sign of the exponent. Injectivity of pushforward by the chart transfers
the equality to \(D\).

`measureLaw_quotientHaar` specializes the result to the direct pushforward
of any Borel Haar measure on \(C\), using `finite_quotientHaar` and
`quotientHaar_right`. With the former as the finiteness instance, the
latter construction of `MeasureLaw` supplies the measure hypothesis of
`unnormalizedTempered` and, for `sameLevi h`, of `sameLevi_integral`
in `ArchimedeanSameLevi`.
