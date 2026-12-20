# The Lie factor on the matching stable orbit

Fix barred coordinates $Y$ on the endoscopic torus $H$. Its matching
point on the simply connected torus $E$ has coordinates $hY$, with image
$ehY$ on the full second torus $G$. Here and below the maps on Lie
coordinates are extended to the splitting field. Assume that $hY$ is
regular and that the required root values at $ehY$ belong to their root
fields. `lieDeltaII_ne_zero` proves nonvanishing of the [symmetric
product](DiagramLieProduct.md) $L$ there. Indeed, regularity passes to
$G$ by the [cover formula](DiagramRootCover.md), and every denominator
is a unit in its field.

`lieOrbit` uses the [splitting data](LieSplitting.md) at the chosen
rational base point $x_0$ and a character $\chi$ on the stabilizer
cohomology. It takes $L$ as the explicit factor in `LieSplitting.orbit`.
The geometric realization of $hY$ by $x_0$, the character identification
and the interpretation of the symmetric product as the endoscopic root
product are inputs to the application. On a rational translate $a x_0$,
`lieOrbit_value` gives $L$ times the character of the inverse splitting
class transported to that point. This uses the left transporter convention
of `LieSplitting` for Kottwitz, *Transfer factors for Lie algebras*,
§§5.6–5.7 and (5.1), pp. 136–137, with the dual element inverted.
The underlying orbit factor extends by zero outside the rational points
in the orbit.

## Normalization and comparison

`lieOrbit_normalization` treats regular reduction on its own. Assume the
root values on $E$ and the denominators have norm one and the characters
are trivial on units. The cover identifies all the root values on $G$,
so every argument of a character has norm one. The Lie product is one.
For a splitting cocycle in the given integral subgroup, trivial on inertia,
with the equivariance and Lang surjectivity assumptions of `class_one`,
the inverse splitting class is neutral. The factor at $x_0$ is therefore
one. No smallness condition for an exponential enters this conclusion.

Suppose the first Lie differential has diagram coordinates $(x,y)$ and
$Y$ has barred coordinates $(u x,(v y)_1)$ for a diagram splitting.
`matched_fields` proves the root field condition under folding and the
centralizer sign description. By `barred_coordinates`, the last central
coordinate of $ehY$ is zero. Assuming Galois stability of the ambient
restrictions, triviality of asymmetric characters off zero and nonvanishing
of the linear product, `lieOrbit_base` applies `lieDeltaII_eq` at this
coordinate. It writes the base value as the linear product times the
character of the inverse splitting class, the expression needed in the
[relative torus calculation](DiagramScalar.md).
