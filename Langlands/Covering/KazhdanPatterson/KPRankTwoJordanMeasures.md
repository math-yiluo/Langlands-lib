# Compact quotient of the Jordan centralizer

Inside the determinant-norm-one adelic group of rank two, a scalar times a
shear has determinant norm equal to the square of the idèle norm of its
scalar. Consequently `jordanNormOne` parametrizes the Jordan centralizer
by a norm-one idèle and an adèle. The map is continuous and bijective by
the matrix description `jordanCoordinates` and its injectivity.

The theorem `rational_jordanCoordinates` identifies the parameters of a
rational scalar times a rational shear with the corresponding principal
idèle and adèle. Multiplication by these rational matrices acts by
multiplication on the first coordinate and addition on the second. Use
`NormOneIdeleClass.exists_isCompact_fundamentalSet` on the scalar coordinate
and `AdelicGroupPoints.exists_isCompact_algebraMap_add_mem` on the shear
coordinate. The compact product maps onto the rational quotient of the
centralizer, proving `compactSpace_jordanCentralizerQuotient`.

Commutativity and `nonempty_twistedGeometricMeasures_of_commutative` supply
common compatible measures for all the Jordan representatives using the one
with eigenvalue one. For any such measures `jordanMeasures_finite` follows
from regularity and compactness of the rational centralizer quotient.
