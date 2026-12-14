# The first Cartan mean in rank two

`CoverSphericalModel.rankTwoFirst` is the dominant exponent $(1,0)$. It singles out the first power diagonal for computing the sum of the two unramified parameters.

Suppose a rank-two cover model satisfies `HasSphericalRecursion` and the chosen uniformizer has order one. Write $q$ for the residue field cardinality, $z_i=z(e_i)$ for the values of a lattice character with the prescribed scalar character, and $D$ for `cartanFactor` at $(1,0)`. Use the spherical vector $f$ for $z$ times the lattice half modulus. For any finite-index normal subgroup $U$ of the integral group $K$ contained in the Cartan stabilizer, `rankTwo_cartanMean` gives

$$
(q+1)\sum_{k\in K/U}f(\kappa(k)t(e_0))=[K:U]q(z_0+z_1)D.
$$

Here the summands use chosen representatives. The stabilizer condition ensures independence of these choices.

The proof uses the permutation averages of `KPSphericalPermutationAverage`. At the identity the normalized average is $z_0$. The simple reflection recursion gives $q z_1$ at the swap after cancellation for $z_0\ne z_1$. The root perturbation of `KPSphericalRecursionCriterion` preserves the scalar character and gives the same formula at equality by continuity. Opposite Bruhat decomposition then gives `rankTwo_congruenceAverage`. The average divided by the Cartan factor takes the swap value exactly on the cell where the bottom right entry of the reduction vanishes, and the identity value on the other cell.

For bottom row $(c,d)$ in the residue field, right translation by the swap and the upper transvections gives bottom right entries $c$ and $ca+d$ as $a$ runs over the field. Exactly one entry vanishes since the row is nonzero. Each right translation permutes the finite quotient. Summing and using `sum_cartanIntegrand` to replace the congruence average by evaluation at the identity yields the stated formula.
