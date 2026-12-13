# Satake weights in quadratic coordinates

This module derives the local diagonal calculation for the unitary chart from the quadratic splitting of the multiplier kernel. It supplies the character calculation for the product comparison of Clozel §6.1, pp. 282–285.

`powers` is the diagonal matrix family with entries given by integral powers of a rational prime. Since coefficient conjugation fixes that prime, `twist_powers` reverses the indices, conjugates the places and negates the exponents. Multiplying the two diagonal families therefore subtracts the reversed conjugate exponents.

`powerWeight` evaluates the base diagonal weight when the family represents a point of the base torus. It returns zero elsewhere. Injectivity of the matrix representation makes the evaluation independent of the witness. `base_weight` applies the torus and radical evaluation to a product of the given diagonal and upper unipotent matrices.

In `upper_weight`, the two matrix copies of a multiplier-one point are its linear coordinate and the twist of that coordinate. The twist preserves upper unipotence and sends diagonal powers to diagonal powers. This gives membership in the extended radical and torus respectively. After scalar extension the torus norm is the group norm, whose first matrix copy is the product computed above. Compatibility of the half moduli then identifies the extended weight with the base weight on the norm exponents.
