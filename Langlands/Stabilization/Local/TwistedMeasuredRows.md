# The compact endoscopic sum from measured stable rows

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.3.9, pp. 968–969, uses a sum of stable compact integrals
over the ambient parameters of an elliptic Levi datum. Its coefficients
have the center indices of vol. 1, II.1.12. Here we form this sum on
the stable geometric inputs of the [measured construction](TwistedSubtraction.md).
The interpretation in VIII.3.9 is on the indicated strongly regular
locus. For other inputs the assertion concerns this same finite sum
with the specified upper perturbation data.

Let \(e\) be the Levi datum and \(A\) its `AmbientTransfers`. For
each elliptic representative \(j\) a `MeasuredTarget` supplies a tree
whose root is identified with the target of \(A_j\), including its
given Levi inclusion. It also supplies a projected height chart and
the inputs of [stable comparison](TwistedStableComparison.md) at all
nodes. In particular the statement is conditional on the link,
spectral and inductive hypotheses used there.

`TwistedMeasuredRowsStatement` constructs a unique family \(J_j\)
of linear maps from stable geometric distributions on the auxiliary
Levi to the duals of the stable target quotients. For each ordinary
representative of a stable test class, its value is the measured
subtraction at the corresponding root. This characterization is
required for every construction on the specified tree.

Write \(m(D)\) for `matrixCenterIndex` of the indicated datum.
For \(d\) in the stable geometric subspace and \(f\) an invariant
source class, the individual integral is
\[
 \sum_j \frac{m(e)}{m(A_j)} J_j(d)(f^{A_j}).
\]
Here \(f^{A_j}\) is the transfer of the ambient datum. This outer
sum uses all elliptic representatives of the translated central
quotient. The exclusion of the unit coset belongs to the inner stable
subtraction. The equality is independent of linear extensions of the
rows beyond the geometric subspace.

For each fixed test class, every row and the combined individual
integral admit a compact bound on the base group of the auxiliary
Levi. Their values vanish on distributions carried on sets disjoint
from the twisted conjugacy saturation of the corresponding bound.
