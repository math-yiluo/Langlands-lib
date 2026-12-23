# Stabilizers in the two rational expansions

Arthur, *A stable trace formula I*, §2, (2.4) and (2.6), divides by the orders of two stabilizers. Fix the rational representative $s$ of the semisimple part and a unipotent lift $a$ in the descendant over $S$.

* `pointStabilizer` consists of rational components of the full centralizer of $s$ having a representative whose conjugation preserves the ordinary local conjugacy class of the unipotent point.
* `pointUnitStabilizer` consists of central units $z$ outside $S$ for which some rational $g$ satisfies $g^{-1}sg=zs$ and conjugation by $g$ preserves that local class. The same test with a second target point defines `UnitEquivalent`.

`carries_iff_conjugateAt` localizes a rational conjugator and compares the transformed label with the local conjugacy condition. For `pointStabilizer_eq` one applies this to the image of each element of the full centralizer, then uses surjectivity of the projection onto the quotient of rational points. For `pointUnitStabilizer_eq` and `unitEquivalent_iff` the comparison is made at each fixed $z$. These results require compatibility of the basis with conjugation, transportability of the source orbital measure and detection of conjugacy at the target. They let the calculation of the denominator of *A stable trace formula II*, (1.4), be applied to the pointwise stabilizers in the original expansions.
