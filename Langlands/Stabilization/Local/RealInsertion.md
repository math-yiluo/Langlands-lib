# The real-place insertion in the splitting formula

`Langlands.Stabilization.Local.RealInsertion.Statement` gives the
real-place substitution in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.7.2 (2), p. 1229. Its inputs come
from the two links of IX.7.4, p. 1108, used **before** imposing (Hyp),
and the compact representative and definition of IX.8.3, pp. 1116–1117.
The sign convention is that of X.3.5, p. 1164.

## Comparison before evaluation

A `System` uses the component nodes, invariant extensions, transfers
and projected fibres of `Archimedean.RealGeometricComparison`. The
finite ordered set of Levi indices has bottom the selected Levi and
top the ambient space. Its test spaces, indices and Weil group are
in universe zero. A decomposition \(d\) is a family of distributions
in the specified subspaces of the endoscopic targets. Write \(Td\)
for their transfer sum. In the following formulas \(I^E\) and \({}^cI^E\)
are sums on this decomposition. The ordinary terms are taken on \(Td\).

Assume the two link statements `RealIntegralLinkStatement` and
`RealGeometricComparisonStatement` and the projected regrouping
`LinkExpansion.RegroupStatement`. `System.Links` requires ordinary
compact coordinates, the endoscopic fibre expansions, equality of
compact theta maps above the bottom and comparison of invariant rows
below the top. It requires a proper interval. Put
\(c\varphi_f={}^c\theta^E_M(f)-{}^c\theta_M(f)\). The result retains
the top term of the difference, as in the proof of IX.8.3,
\[
 {}^c I^E(d,f)-{}^c I(Td,f)=I^M(Td,c\varphi_f)
                      + I^E(d,f)-I(Td,f).
\]
In particular the comparison at the ambient index is still open at
this stage.

## Evaluation on a component

For a `RealLevi` \(X\), assume the orbital density statement of
`Density` at every regular point and `WeightedReal.RealInvariantQuotientStatement`.
The latter supplies the almost compact extension of MW V.1.2.
There is a unique family of linear evaluations on \(X.\mathrm{Iac}\)
computing the twisted orbital integrals on representatives and
satisfying the conclusions below. The measures and character are those
of \(X\).

`Component` specifies a set of regular points, their distributions in
the common Levi coordinates, the projection of bottom values to this
component and the epsilon map. At a specified point \(p\) the bottom
row must compute the actual orbital integral on representatives of
the projection. The compact gluing input from the archimedean epsilon
construction of IX.8.2–3 is explicit. For each test there is a smooth
compact representative \(g\) for the **compact** difference on every
decomposition of these points, and the given epsilon value is the
class of \(g\) minus the projected \(c\varphi_f\). This allows \(g\)
without a prescribed compact type.

For every such \(p\) and every decomposition with \(Td=\gamma_p\),
\[
 I(\gamma_p,f)-I^E(d,f)=-I^M(p,\epsilon_M(f)).
\]
The endoscopic value is independent of that decomposition. Application
uses ambient strongly regular points in the selected set and a transfer
decomposition for each. Existence of those decompositions, the link
data, compact gluing and the global identification of the real component
are separate inputs. This local statement does not assert the global
trace identity.
