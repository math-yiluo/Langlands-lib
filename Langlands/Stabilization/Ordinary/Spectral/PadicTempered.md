# Tempered coefficients on the p-adic Levi interval

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.4.2, pp. 1183–1184, define the invariant weighted character
by subtracting the proper terms. For a tempered inducing object on the
imaginary contour the ordinary Levi map gives the leading coefficient,
so the invariant character vanishes for a proper inducing Levi. We give
the calculation in ordinary coordinates for the local problem of Arthur,
*A stable trace formula I*, §6, p. 88. The rational Fourier realization
uses Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.7, p. 39, and §6.4, pp. 133–135.

## Trace coordinates and height components

Fix `PadicCharacters` on the inducing group \(M\). On an almost compact
orbital class \(x\), `atHeight` takes the compact component at \(y\),
chooses a linear representative and evaluates all the distribution
characters. `Rows.stableHeight` instead transfers that component to the
stable target and applies the specified linear form. `transform_height`
identifies the latter with the unweighted spectral transform of the
former, by the right inverse property of the representative and the
matched-test identity in `PadicInversion`.

For a coordinate admitting a finite inverse on inducing tests,
`atHeight_eq` proves that its value on the class of any almost compact
representative is the trace on that representative's height slice. Indeed,
applying the inverse to the preceding transform recovers the coordinate,
and every transferred component is independent of the representative.

Suppose this coordinate is equivalent to the representation of a
`TemperedOmega` with ordinary origins. Given a weighted family and a map
\(\Phi\) satisfying `IsRationalPhi`, `rational_height` identifies its value
on \(\Phi(f)\) with the Fourier coefficient of the **ordinary** trace of
the weight times the integrated action, on the slice of \(f\) at the
projection of \(y\). Choose a representative of \(\Phi(f)\), replace the
trace by the equivalent inducing trace with identity intertwiner, and use
`PadicOrigin.ordinary_family`. One compact picture and weight suffice for
all heights and tests. The measure is explicit and the usual normalization
is probability Haar.

## Invariant subtraction and matching

Let \(C\) be a system of ordinary Levi maps and \(Z\) the map from the
inducing quotient at \(m\) to the almost compact quotient of \(M\).
For \(T=\texttt{atHeight}(y)\circ Z\), `temperedBlock` uses the leading
row \(T\circ C_{mg}\). `invariant_row` proves that the output of the
invariant recursion is the row supported at \(m\) with value \(T\). The
full triangular expansion has just that summand, hence uniqueness gives
the claim. `proper_zero` and `diagonal_eq` read off the two cases. This
algebraic calculation applies to the entire chosen vector. Its spectral
interpretation above is coordinate by coordinate and requires the ordinary
map to realize the stated rational coefficient.

`Rows.change` constructs the leading matches for `PadicBlock.Change`.
Assume the test and class matrices commute with the two Levi systems.
After projection by \(Z'\) on the second inducing quotient, the column
of the class matrix at the inducing Levi is \(Z\) at \(m\) and zero
elsewhere. Apply \(Z'\) to the matrix identity and remove these zero
terms. If the scalar leading forms are `stableHeight` on the resulting
ordinary Levi maps, linearity and `transform_height` give the desired
row formula. Determination on the stable target then yields a match.
The construction requires these input identifications and supplies no
continuation to a nonimaginary contour.
