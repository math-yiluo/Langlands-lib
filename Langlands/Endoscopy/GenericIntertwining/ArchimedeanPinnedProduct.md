# Product of pinned wall integrals from one scalar comparison

Fix a root spectrum \(D\) and constants \(q_\alpha\in\mathbb C^\times\)
attached to oriented directions. For compact labels \(i,j\), the entire
factor `RootSpectrum.pinnedEntire` has unit value
\[
 U_{ij}(s)=\prod_{\alpha\in C_{ij}}
 q_\alpha E_{D_\alpha}(s(H_{i,\alpha})).
\]
Here \(C_{ij}\) is the crossing set, \(E\) is `WallSpectrum.shiftedUnit`
and \(H_{i,\alpha}\) is the axis transported to label \(i\).
Its complex value is `RootSpectrum.correction`. The identity
`pinnedEntire_mul` uses `correction_mul` to obtain the product of
`pinnedFactor` over the crossing directions after multiplication by
the Arthur wall multiplier.

For labels \(i,j,k,l\) with \(k,l\) in the same chamber,
`pinnedUnit_mul` proves that
\[
 U_{ij}(it)U_{jk}(jt)=U_{il}(it)
 \prod_{\alpha\in T_{ijk}}q_\alpha q_{-\alpha}\det(D_\alpha)(-1).
\]
The notation \(it\) means transport by the lift of \(i\).
The proof pulls each factor back to the same parameter \(t\), then
uses `prod_crossings_returns`. The extra directions \(T_{ijk}\) are
those lost at \(j\) and regained at \(k\). On their negatives the
axis changes sign and the blocks are dual. `ReturnScales` imposes the
self-dual epsilon scales on these directions, so `shiftedUnit_pair`
evaluates the paired factors. The resulting `returnScalar` is constant.
Evaluating at zero and cancelling the direct unit gives
`pinnedUnit_mul_of_zero`.

For compact lifts \(a,b,w\), take the four labels to be the base,
the lift of \(a\), the exact composite and the lift of \(w\).
`RightDefect.same` identifies the last two chambers.
`pinnedIntegralProduct` requires `returnScalar` to equal the scalar of this
defect. `pinnedIntegralProduct_of_zero` instead requires the unit equation
at zero. Both deduce `IntegralData.ProductLaw` by `productLaw`,
including its existence assertions and equality for independently
chosen normalized families on their common regular domain.

The hypotheses retain irreducibility and unitarity, Cartan-paired
bases, nonzero scale, trace axes, wall tests and `ReturnScales`.
Each of the three measures and multipliers must match its root volume
and product of pinned factors up to compensated dilation. The constants
\(q_\alpha\) are inputs. Their identification with the appropriate
inverse lambda factors and the classical central character comparison
are separate mathematical questions.
