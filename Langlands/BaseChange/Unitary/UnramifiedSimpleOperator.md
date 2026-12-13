# Independence of the simple representative

`SimpleStep.polynomial` proves `IsPolynomialIntertwiningFamily` for the operator of `UnramifiedSimpleRegularization`, assuming the inputs of `SimpleStep` and that the inversion set is the singleton simple index. This implements the simple case of the cleared standard integral, derived from Casselman, *The unramified principal series of p-adic groups I. The spherical function*, §3, printed pp. 397–399.

Two level representatives of the same Weyl class differ on the right by a level element centralizing the Borel torus. To see that it belongs to that torus, restrict to the maximal split torus. Over the infinite ground field, `normalizerPointsInfiniteField` identifies its point centralizer with the rational points of the algebraic centralizer. The latter is the Borel torus by `torusCentralizer_splitInclusion`. The argument uses the split inclusion and point maps of the rational models, as in `RationalRelativeWeylCoordinates`.

Since the torus normalizes the opposite radical, the two domains of integration agree. Left covariance by their ratio contributes one because the spherical character is trivial at the level. Transporting both the normalized measure and integrand therefore gives the cleared integral identity for each representative. Right translation and `FlatLaurent.row` give the required row at each level point. On a standard spherical vector translation by a level point acts trivially. The singleton inversion set identifies the factors in both formulas with the corresponding products.

Source `casselman-1980-unramified-principal-series-spherical-function`, SHA-256 `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
