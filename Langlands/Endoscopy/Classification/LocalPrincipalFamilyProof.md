# Levi rows at the identity of a central family

`PrincipalCuts.centralFamily` proves `CentralFamilyStatement` using
`PrincipalCuts.measuredRows` and `SimultaneousTransfer.Bifactor.leviBifactor`.
This is an internal consequence of the measured restriction and central
translation conditions. It makes no regularity assumption at the identity
parameter.

First restrict the specified ambient row at \(t\) to obtain a Levi row \(U\).
Translate its two lists by the inverse central elements and multiply the
source factors by \(\chi(t)^{-1}\) to obtain \(R\). Central translation
commutes with twisted conjugation, so the centralizer does not change.
Transport the same orbit measure across this equality. Integrability follows
by pulling a test back along left translation. The point, discriminant and
orbit measure determine the orbit data, so translating the finite lists
retains their multiplicities. These choices give the asserted translation
from \(R\) to \(U\).

To compare two restrictions lying over `Row.Along`, pull back the compact
set in each ambient volume comparison by the inclusion. The measure of the
resulting set on the common Levi centralizer is the same for both Haar
measures. This volume is positive by hypothesis and finite by compactness
and closedness of the ambient centralizer. Haar uniqueness up to scale
therefore gives equality, and `QuotientIntegration.IsCompatible.unique`
gives equality of the quotient measures. Substitute the two discriminant
equations from `Extends` in the cross multiplication in `Descent.Along`.
Cancelling the positive half moduli and Jacobians gives equal Levi
discriminants.

For the source factors, `factor_eq` applies the bifactor comparison to
the graph of the source bijection. Given a source entry, the source is
nonempty, so `Row.Factors` provides a base pair with equal factors.
The comparison with scale one then gives equality at every pair on the
graph. For an empty source there is nothing to compare. Applying this
argument to both restrictions carries the ambient character law to the
Levi rows.

For any two open levels, continuity puts both central elements in the
specified levels near \(1\). Local constancy also gives \(\chi(a)=1\)
there. This neighborhood, intersected with the one from `CentralFamily`,
contains an \(a\) avoiding the roots of the given nonzero polynomial.
Indeed the units embed openly in the field and the field has no isolated
points. Restrict the ambient row at \(a\) and compose the two translations
at \(t\) and \(a/t\). Their product has parameter \(a\) and trivial factor
multiplier, giving precisely the shift required by `Row.enlarge`.
