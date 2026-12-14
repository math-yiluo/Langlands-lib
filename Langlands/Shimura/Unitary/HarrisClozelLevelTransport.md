# Transport of level Hecke actions

Let $e:G\simeq H$ carry $K$ onto $L$, and let $f$ identify the pullback of a
complex representation of $H$ with a representation of $G$. Then
`levelFixedEquiv` identifies the $L$-fixed space with the $K$-fixed space.
The spaces are simultaneously nonzero. Rational level Hecke elements whose
complex functions agree under $e$ act compatibly under this identification.
In particular the scalar conditions on these spaces are equivalent.

For a splitting chart identifying a representation with an automorphic local
realization, `levelScalar_iff_standard` gives the scalar condition for the
standard spherical operator when the levels correspond and the test pulls
back the standard double-coset indicator.

## Origin and proof

This is algebraic transport of the coset action in `LevelHeckeAlgebra`.
The equality `fixedVectors_comp_mulEquiv` and the representation equivalence
identify the fixed spaces. Reindex the finite action sum by the induced
bijection of quotient sets. The coefficient hypothesis identifies the supports
and coefficients, and the intertwining identity identifies the translated
vectors. Bijectivity then transports the scalar condition in both directions.
The specialization uses `rationalStandardHecke_apply` and
`standardHeckeOperator_eq_level`.
