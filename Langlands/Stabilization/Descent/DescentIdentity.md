# Endoscopic expansion at the identity

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.8.2, p. 918, identify the sum of transferred unipotent distributions with
the endoscopic coefficient at the identity by VII.1.10. The definition of
`GeometricCoefficients.System.Parameters.AE` involves a sum over a parameter
fibre for each endoscopic term. `DescentIdentityStatement` explains why that
sum has just one term under the ordinary identity markings.

`Origin` specifies the pair representing the identity, with torus coordinate
$1$. All roots are outside type 3, their reflections generate the Weyl group,
and the Weyl group fixes this parameter coordinate. `Mark` identifies its
class with the image of the orbit of an actual point with value $1$ under
`chi`. The changes of VII.1.7 are endoscopic, in particular bijective on
torus parameters, and are required to preserve the markings there.

The first assertion computes both connected centralizer Weyl groups and the
inverse image on `Stab`. The second applies this to every lower occurrence
of a `System`. `Expansion.Index` consists of its listed terms and one extra
term precisely for a quasi-split inner occurrence. The listed coefficients
are `Coefficient.mwCoefficient`, with the supplied global data. Transfer is
dual to the test transfer after evaluation by the fixed lift of stable
tests. The extra term has coefficient one and contributes `SA` itself.
`Expansion.endoscopic` and `Expansion.invariant` use the same marked source
parameter. The conclusion expands the former as an equality of linear forms.

The statement requires the identity markings, ordinary root hypotheses
and compatibility of their torus coordinates. It does not identify
Tamagawa numbers, prove ordinary stabilization or remove the dependence
on the chosen lift.
