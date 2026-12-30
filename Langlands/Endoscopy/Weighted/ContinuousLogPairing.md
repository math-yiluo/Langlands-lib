# A continuous pairing for extendible cochains

The normalization in Mœglin–Waldspurger I.6.3 uses the inverse of a torus pairing. This module constructs a pairing for a specified logarithm cup and character of continuous Galois cohomology, on the part where local extension to the Galois group is available. It is an internal construction for the arithmetic calculation of the relative constant in Waldspurger §5.4.

## Addition of classes

`galoisClass_mul` identifies multiplication of locally constant factor sets with addition in continuous degree-two cohomology. Lift each homogeneous cocycle to the kernel of the differential by mapping the scalar module into cochains. The inclusion of cycles is injective and homogenization takes the product to the sum. Applying the homology projection gives the formula. For `ExtendsLocally.unitClass_mul` the needed product identity on the Galois group follows from equality on the dense image of the product of two Weil groups. The extensions are continuous for the discrete topology on the units.

For `LocalLogs.mul_left` the same logarithm works for both geometric cycles, and the boundary cup is multiplicative. For `mul_right` choose a logarithm for each dual cycle. Their product is extendible and lifts the product of the cycles. `LocalLogs.of_log` allows this choice when evaluating the product. Multiplicativity of the factor set now gives addition of continuous classes in the second argument too.

## Pairing and adjunction

`extendible` strengthens the given regularity condition on a cochain by requiring restriction from a locally constant cochain on the Galois group. Maps of complexes preserve this condition by composition. `LocalLogs` at the two identity pairs supplies the extension of the individual action orbits. Thus `at_cycles` provides all the extension tests at any two cycles of the strengthened complexes.

`LocalLogs.pairing` evaluates the resulting degree-two class by a given additive character with values in the multiplicative group of nonzero complex numbers. The two addition laws give bilinearity, and `geometric_boundary` and `dual_boundary` give independence of the cycle representatives. The value outside the cycle locus is set to one.

`LocalLogs.natural` proves adjunction for the pairings using the same character when there is a compatible logarithm map and the two evaluations on integral periods are adjoint. It applies `LocalLogs.adjoint` to the cycles obtained by pushing on opposite sides. No extension of this pairing to arbitrary continuous Weil parameters is asserted.
