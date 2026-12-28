# Reflection tests on the walls of the diagram

This module combines the absolute calculations for one wall in the study of the normalization comparison of Mœglin–Waldspurger I.6.3 (13), p. 164. The reflection argument is a derived reduction.

`Direction.PairTori.Wall` fixes a positive direction with the first-root property and a chamber adjacent to the specified reflection. It uses the same outer and inner sections on each side for all cases. Its inputs are the absolute wall representatives, the twists up to inversion, the geometric and logarithmic reflection actions with trivial scalar action at the reflection, pullback of logarithmic root characters, and the two pairs of power formulas on the norm lattices. The geometric coroot exponent is prescribed by the row. The logarithmic coroot exponent must be odd. The root exponents may differ.

`Wall.direction` uses these chamber sections. For the given reference cup, `Wall.blocks` first passes the logarithmic action and power formulas to the dual torus using the surjections in the cup data. It then constructs all the inputs of the row test.

* For two values equal to one, the geometric and dual point parameters are computed on the highest lifts. Both coroot formulas give the required diagonals.
* For geometric value one and dual value minus one, the double gives adjacent pairs. The geometric lift uses the pinning lines, with the rational coefficient fixed under the assumed field maps. The dual lift uses the highest-root copy. Its power diagonal sends minus one to the constant tuple of minus ones by oddness. The logarithmic period construction uses the same exponent.
* For the reverse signs the geometric diagonal uses the odd row exponent. The positive dual block uses a square root of two in the complex units. The logarithmic root power gives the factorization through the coroot norm used in the slice calculation.

`Wall.test` applies the row test under the hypotheses on the lifted symmetries, point values, scalar actions and algebraic closure. It proves `ReflectionTest` for that element. It leaves the construction of the wall inputs for the simple reflections and the comparison of the reference cup with the original pairing to further arguments.
