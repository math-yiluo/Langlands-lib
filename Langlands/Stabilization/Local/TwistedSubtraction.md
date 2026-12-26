# Compact stable subtraction on a tree of auxiliary spaces

This specializes the [stable recursion](StableTheta.md) to the measured
compact terms in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.2.5, pp. 960–961. It includes the compactness
assertion following the proposition. The criterion for the proposition
retains the descent condition proved in the comparison argument of
VIII.4.2.

## Input

Fix one auxiliary Levi space \(Y\). At every node use an upper
quasi-split inner triplet with trivial Weil class, a finite Levi system
with greatest element, and compatible auxiliary extensions above \(Y\).
`MeasuredNode` includes the measured perturbations, compact maps,
presentation and translation laws of [central averaging](TwistedCentral.md).
It also includes the unweighted projection, support lifting and measure
comparison hypotheses of [geometric descent](TwistedCentralStable.md).
These specify the ordinary compact term via its point integrals.

The matrix data use the untwisted Levi and ambient dual realizations,
an elliptic principal Levi datum with parameter one and center index
one, and `CentralParameters` with trivial cocycle, initial parameter
one and the unit coset removed. The representatives cover the elliptic
part of the fixed-center quotient with that exclusion. The coefficient
\(i_{i,s}\) is `Coefficient.iLevi` for the attached ambient datum and
the specified Levi datum. As in the local weighted formalism, the
matrix realizations and their matching data are supplied together.

`MeasuredTree` specifies a child \(j(i,s)\) for each representative
and strict decrease of the dimension of the derived Lie algebra. The
[averaged matching hypotheses](TwistedCentralTransfer.md) apply to the
upper transfer at that representative and the auxiliary space at its
child. Existence of these compatible coordinates is assumed.

## Construction and conclusions

`TwistedSubtractionStatement` asserts existence and uniqueness of a
`Construction`. Its projections are induced by the identity on tests,
its transfers \(T_{i,s}\) satisfy the matching equations and commute
with the two averages, and its ordinary terms \(I_i\) evaluate by the
sum of measured central integrals on every finite presentation.

Use ordinary auxiliary classes as input to the subtraction. Write
\(U_i(d)\) for `raw` at a stable geometric distribution \(d\).
Write \(V_i(d)\) for `row`, obtained by applying the subtraction with
values in the dual of the geometric space to linear lifts of stable
classes. Then
\[
 U_i(d)(x)= I_i(d)(x) -
 \sum_s i_{i,s} V_{j(i,s)}(d)(T_{i,s}x).
\]
For fixed \(d\), a family \(r_i\) on stable classes satisfies this
recursion with left side \(r_i(\pi_i x)\) and smaller terms \(r_j\)
if and only if each \(U_i(d)\) kills \(\ker\pi_i\) and \(r_i=V_i(d)\)
for all \(i\). Thus the choice of linear lifts in the definition has
no effect once descent holds.

For either \(U_i\) or \(V_i\), each fixed input class admits a compact
set in the lower group of \(Y\) such that the value vanishes for
every \(d\) carried on a set disjoint from its twisted conjugacy
saturation. This estimate holds even before the descent condition
is established.
