# Rational unipotent factors in a component

For comparing the rational classes in a change of central extension as
in Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 18–22, one needs to lift unipotent points. A rational lift through
the extension need not itself be unipotent. The internal construction
here extracts its unipotent factor over the ground field.

Over a characteristic zero field, `Component.exists_semisimplePart`
proves existence of the multiplicative Jordan decomposition for the
rational points of a component, using the representation definitions
of semisimplicity and unipotence. `unipotentFactor` takes the inverse
of the chosen semisimple part times the original point. Uniqueness of
the semisimple part proves the formula for any such part, and
`HasSemisimplePart.map` gives functoriality.

## Proof of existence

Choose a closed embedding into a general linear group and decompose
the matrix over the ground field as $AB$ with commuting semisimple
$A$ and unipotent $B$. `matrix_part` identifies $A$ with the additive
Jordan semisimple part using the nilpotent summand $A(B-1)$.

Over the algebraic closure, the exponential polynomial matrix of
`JordanComponents.exists_expPoly_matrix` specializes on the diagonal
to the powers of the given point. `exists_expPoly_point` lifts the
family through the closed embedding. Setting the polynomial parameter
to zero gives powers of the first factor, so
`isSemisimple_of_expEval_pow` proves its semisimplicity. Uniqueness
in the additive decomposition identifies this factor with the extension
of $A$. Specialization at $(1,0)$ now realizes that matrix in the group.

The resulting geometric point is fixed by every Galois automorphism
because its faithful matrix has entries in the ground field.
`TorusTransporter.exists_rationalExtend_of_fixed` descends the point.
The geometric closed-matrix criterion places it in a geometric torus,
giving semisimplicity in every representation. Cancellation identifies
the matrix of the remaining factor with $B$. The closed embedding
criterion for unipotence and injectivity on points prove unipotence and
commutation in the group.
