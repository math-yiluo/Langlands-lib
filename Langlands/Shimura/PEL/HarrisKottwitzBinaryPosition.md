# Binary relative position at the unramified prime

`CrystalPeriod.BinaryPosition` records two level elements taking an extension point to a cocharacter point, with every labelled exponent zero or one. The number of ones at a complex embedding is `BinaryPosition.count`. This is an internal way to separate the lattice bounds in the Harris local test from the Hodge multiplicities.

`MatrixBounds.position` applies geometric diagonalization and the Iwasawa right translation to remove diagonal units. The two bounds persist under level translation. Integrality of each diagonal entry gives a nonnegative exponent, and integrality of the corresponding entry of the inverse multiplied by the prime gives the upper bound one.

`BinaryPosition.detExponent` identifies the determinant exponent with the count. If these counts equal the Hodge function, the relation at two conjugate labels and positivity of the rank force the similitude exponent to be one. `BinaryPosition.hodgeTranslate` uses Frobenius invariance of the cocharacter, existence of a minuscule point in the test support and uniqueness in geometric coordinates. Undoing the two level elements then gives the required translate.
