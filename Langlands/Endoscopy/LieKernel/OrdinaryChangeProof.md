# Invariance of the ordinary comparison and the change of transfer factor

`ordinaryChange` applies `ordinaryChange_of` to the Weil index formula for
root orbits, uniqueness of relative values, and the rational image theorem
for ordinary rows. The reduction uses `kernelChange` for both groups.

## Variation of the factor

On an image pair \((y,x)\), choose a diagram. Its rational image in the
quasi-split group \(S\), together with compatibility, implies `C.CarriesRoots`.
This justifies both the identification of the endoscopic roots and the use
of relative value uniqueness.

`relativeValue_change` transports the first diagram of a relative value
while keeping the second fixed. The two root-orbit formulas use the same
Cartan indices after transport to the torus in \(S\). The common indices
cancel, and the product of signs for the complementary roots is
\[
q=\frac{\gamma(P')\gamma(Q)}{\gamma(P)\gamma(Q')}.
\]
Starting with the relative value of the pair against itself gives \(1\)
since \(\Delta(y,x)\ne 0\). Transport gives \(q\).
`delta_eq_of_relativeValue_transport` compares this with the relative
value supplied by `OrdinaryGeometry` for \((\sigma y,\tau x)\) against
\((y,x)\). Uniqueness applies even when the two sets of diagrams differ.
Thus \(\Delta(\sigma y,\tau x)=q\Delta(y,x)\).

## Comparison of the sums

`ordinaryComparison_change` keeps the original existence proof for the
finite representatives. If there is no rational image anywhere in \(S\),
any image in \(G\) would supply one by its diagram. Both sums are then empty.

Otherwise each admitted row \(y\) has a rational image in \(S\) shared by
its stable class. Transport gives an admitted row \(\sigma y\), and
`delta_change` in both directions identifies the image fibres via \(\tau\).
In `ordinaryAt_change` the representatives of the first fibre and stable
class are moved by \(\tau\) and \(\sigma\), respectively. The second argument
\(z\) and the reverse fibre stay fixed. Compatibility equates the toral
normalizations on each image pair and on the stable class through its common
image in \(S\). Consequently the same scalar, the normalization ratio at
\(z\) divided by that at \(y\), factors out of both sums. The multiplier
\(q\) accounts for the change of the outer Weil indices. This calculation
works for an empty first fibre as well, since it never divides by a sum or
chooses a point of that fibre. Interchanging the two sets of Fourier data
gives the converse implication.
