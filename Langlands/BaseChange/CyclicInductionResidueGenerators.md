# Generators with irreducible residual restriction

`cyclicInductionResidueGenerators` proves `CyclicInductionResidueGenerators`.
Suppose an integral basis for $E/F$ of degree $d>0$, a common uniformizer and the
residue cardinality relation $q_E=q_F^d$ are given. There exists a rank-one integral
unit $\delta$ such that the restrictions of $\delta$ and $\delta^2$ have irreducible
characteristic polynomial over the residue field after reduction. For every
rank-one integral unit $x$, the same holds for $x(\delta^i)^{-1}\delta$ for some
natural number $i$. Consequently a character constant on this irreducible locus
must be trivial on integral units.

The finite-field argument extends `ResidueRigidity.irreducible_charpoly_of_orderOf`
to the square of a matrix $X$ of order $q^n-1$ over $k$ of size $q$. The order of
$A=X^2$ is at least $(q^n-1)/2$. Thus $k[A]$ contains more than $q^{n-1}$
elements, counting zero and the powers of $A$. Its dimension is exactly $n$ by
`finrank_adjoin_le`. As in the maximal-order argument, division by any monic
annihilating polynomial shows its degree must be at least $n$, since the lower
powers would have to span the algebra. By `finrank_adjoin_eq_and_eq_pow`, every
nonzero element of $k[A]\subseteq k[X]$ is a power of $X$, hence invertible.
Cayley–Hamilton therefore forces a factor of any factorization of the characteristic
polynomial to annihilate $A$, making the other factor constant.

Lift a rank-one matrix of maximal order in the residue field of $E$ to $\delta$.
The common uniformizer and integral basis give order preservation under restriction
by `IsIntegralBasis.orderOf_map_residue_restrictionIntegral`. The maximal-order and
square lemmas now apply. Every rank-one residue matrix is scalar, so the nonzero
ones are powers of the reduction of $\delta$. Choosing the exponent for the residue
of $x$ makes $x(\delta^i)^{-1}\delta$ have the same reduction as $\delta$.
