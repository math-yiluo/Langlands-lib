# Convergence with possibly vanishing Jacquet integrals

This module supplies a convergence argument for the product in Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 120. It uses the limit formula from `KPRankTwoProductHaar`. The adelic integral of an integrable standard tensor equals the normalized product once the product over finite places converges (`integral_eq`).

`multipliable` proves convergence given an auxiliary standard tensor with the same factors outside a finite set. The auxiliary tensor must be continuous and integrable with every factor nonzero at zero. Restriction to one coordinate gives continuity of each factor. Taking absolute values at finitely many places preserves integrability by a measurable phase correction of modulus one. Taking absolute values everywhere gives a strictly positive adelic integral, so the limit formula forces every local integral of an absolute value to be nonzero.

If a desired finite-place integral vanishes, the partial products are eventually zero. Otherwise replace the exceptional factors and all infinite factors of the auxiliary tensor by their absolute values. The normalized infinite-place product can now be cancelled in the limit formula. Every finite-place integral of the modified tensor is nonzero, so convergence survives the finite change back to the desired factors.
