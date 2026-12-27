# Regular geometric transfer and height coefficients of compact traces

The local spectral comparison in Arthur, *A stable trace formula I*,
§6, pp. 88–89, depends on the height \(X\). We consider the compact
trace lines that occur after descent in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.5(i),
pp. 1195–1196, especially formula (1). The height convention is
that of `WeightedFourier`, following Arthur, *Intertwining operators
and residues I. Weighted characters*, §7, p. 50.

## Geometric input

Fix a nonarchimedean local field \(F\) of characteristic zero.
`RegularGeometry` realizes a pair of linear forms by an actual pair
of weighted orbital distributions from `ComparisonInputs`. The
ambient and Levi twists are identity automorphisms and the two
twisting characters are trivial. The same element of `regularGeom`
and the same map into the ambient test quotient are used on both
sides. These identifications must include the chosen Haar coordinates.

The input is `EndoscopicWeightedIdentityRegular` on the specified
data, the regular geometric comparison of Mœglin–Waldspurger,
vol. 1, III.7.4(1), pp. 401–402. One can instead supply the full
`EndoscopicWeightedIdentity` of II.1.16(i), p. 259. `restrict` uses
`sourceStabilityLaws` to remove the two Haar lines, restrict to
regular support and restore the measured assertion. `comparison`
uses the same coordinate criterion to compare the two forms on
every input test. Application to the ordinary local geometric
theorem requires these realizations and its comparison on their
rows.

## From orbital identities to trace lines

`PadicTraceGeometry` uses `LocalComparison` for the Weil group of
\(F\). It supplies the above realizations for each designated
regular row of each Levi pair. `stabilized` proves the geometric
equality required for the compact theta argument. The other data
are a `PadicInterval` for each Levi, with its support, descent,
chamber and elliptic separation data and the assembly of stable
transfers on height slices.

`theta` applies `padicTheta` with the proofs `LinkPair.comparison`,
`OrbitalChart.compactClass` and `Schwartz.cuspidalSeparation`.
This is the conditional route of vol. 2, VIII.3.8, p. 968 and
VIII.4.3, pp. 973–974. Then `trace_eq` invokes `traceTransfer` on
the resulting theta comparison and the geometric equality. It gives
equality at each parameter where both compact trace functions are
continuous, using the tempered and meromorphic data of `TraceLine`.

## Coefficients

For a height map \(H\), subgroup \(Z\) and twist measure \(d\xi\)
on the dual of \(H(M)/H(Z)\), put
\[
 c_X(J)=\int J(\xi)\,\xi([X])^{-1}\,d\xi .
\]
The line and its parameter can both depend on \(\xi\). Write \(J\)
for its ordinary compact value and \(J_a\) for `summand`, the
compact stable subtraction evaluated on the transferred lift for
translate \(a\). If the parameters are regular almost everywhere
and the phased terms are integrable, `coefficient_eq` gives
\[
 c_X(J)=\sum_a w_a c_X(J_a),
\]
where \(w_a\) is the elliptic weight in `TraceLine.endoscopic`.
The proof substitutes the trace equality almost everywhere and
integrates the finite sum term by term.

`shifted_eq` applies this to each shifted family separately and
interchanges the two finite sums. The chamber factor is its relative
volume in the specified ball times \(\exp(-\epsilon_i(X))\). The
same weights, shifts and phase occur on both sides. The choices
of height axis, contours, shifts and normalization are inputs. The
result treats compact trace lines. Recovering the invariant
character on the original test further requires the descent and
proper Levi comparisons of X.4.5(i).
