# Component determinant for an integral order action

`CrystalPeriod.crystalOrder` realizes an action of a commutative ring on an abelian scheme over a perfect field of characteristic `p` by pullback on the integral Dieudonné module of its torsion tower. Commutativity absorbs the reversal of multiplication. This action commutes with Frobenius. An integral quadratic relation on a ring element gives the corresponding `QuadraticOperator` when the chosen Witt roots have the specified sum and product and their difference is a unit.

`crystalOrder_determinant` assumes cotangent compatibility of the realization. Suppose the Lie characteristic polynomial at the element is a product of powers of the two reduced linear factors with exponents `m,n`. In equally indexed bases, the matrix of Frobenius into the first component from the component indexed by its inverse Frobenius image has nonzero determinant of Witt order `m`.

The proof identifies Lie sections with the dual of the Frobenius quotient by `tangentLie`. Naturality of cotangent compatibility and `towerLie_map` turn the action into precomposition with the pullback. The required square follows from functoriality of the first torsion inclusion. Conjugation preserves the characteristic polynomial, so `componentF_order` gives the result. This derives the integral comparison for use with CM Lie characters.
