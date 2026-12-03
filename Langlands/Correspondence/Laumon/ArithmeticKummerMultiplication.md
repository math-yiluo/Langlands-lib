# Multiplicativity of the arithmetic Kummer line

The Kummer product in Laumon's generic chart calculation uses the same character
on both factors. `nonempty_iso_condensedKummerLine_mul` derives that comparison
from the quotient rule for Kummer character lines.

A root of a unit gives a section of its finite étale root cover. The adjoint of
evaluation at this section identifies the character image with the coefficient
unit, giving `nonempty_iso_condensedKummerLine_of_root`. In particular the
Kummer line of \(1\) is trivialized by its root \(1\). Applying the quotient
rule to \(g/g\) then identifies the two opposite-character lines of \(g\) as
tensor inverses. Applying the same rule to \((fg)/g\) and tensoring by the line
of \(g\) gives the product comparison.

`nonempty_iso_pullback_kummerLine_mul` applies this comparison on a connected
scheme over the field of definition of the primitive root. The Kummer
pullback theorem identifies each derived pullback with the character line of
its pulled-back coordinate in degree zero. Local freeness identifies the
degree-zero ordinary tensor product with the derived tensor product.

[Laumon 1987, proof of (2.5.3.1), printed p. 166](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
