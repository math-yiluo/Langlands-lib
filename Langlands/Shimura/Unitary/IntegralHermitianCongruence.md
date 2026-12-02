# Integral Hermitian congruence

`exists_integral_orthonormal_basis` works over a commutative local ring with an
involutive star. It assumes that `2` is a unit and that each star-fixed unit
`a` has a unit `u` with `star u * a * u = 1`. Under these assumptions each
invertible Hermitian matrix is congruent to the identity by an invertible
matrix over the ring.

An invertible matrix has a unit entry in each row, since the dot product of
that row with the corresponding column of its inverse is `1`. If all its
diagonal entries are nonunits, choose an off-diagonal unit `a` in row `i`
and column `j`. Replacing the `i`th basis vector by `eᵢ + a⁻¹eⱼ` makes its
diagonal entry `2` plus an element of the maximal ideal. With this unit pivot
in the first block, a triangular change of basis kills the upper off-diagonal
block and scales the pivot to `1`. Hermitian symmetry kills the lower
off-diagonal block, and invertibility of the block diagonal matrix gives
invertibility of its Schur complement. Induction applies to that complement.

This elementary congruence supplies the integral lattice comparison for
unramified Hermitian forms in the good-primes argument. For the use of
self-dual lattices in the unramified setting, see R. E. Kottwitz, *Points
on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
(1992), §7, Lemma 7.2 and Corollary 7.3, pp. 395–396.
