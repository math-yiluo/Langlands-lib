# The adjacent integral on two blocks

Equation (0.1) of F. Shahidi, *Fourier transforms of intertwining operators
and Plancherel measures for GL(n)*, American Journal of Mathematics 106
(1984), 67–111, printed page 72, uses the unsigned block Weyl matrix and
the upper radical in the swapped block order.

`permutation_twoBlocks_swap_inv` evaluates the inverse block permutation on
the two standard coordinate inclusions of the swapped shape. It preserves
the position inside each block and agrees on both inclusions with Shahidi's
permutation. Applying the permutation matrix homomorphism gives the identity
of unsigned matrices.

`adjacentRectangleRadical_twoBlocks` compares matrix entries in the swapped
shape. The diagonal blocks are identities and the lower-left block vanishes.
The upper-right block has the entries of the input rectangle by
`adjacentRectangleRadical_apply`. The cast from the swapped total rank carries
each of these four blocks to the corresponding block of
`Shahidi.intertwiningUnipotent`.

`intertwiningIntegral_twoBlocks` rewrites the adjacent operator as a weak
integral against the entrywise product of the given field Haar measure.
Replacing the signed inverse lift by the unsigned matrix contributes
\(\omega_0(-1)^n\), where \(\omega_0\) is the scalar character of the first
block. This character value is nonzero. Rescaling the weak integral by its
inverse gives the result for `Shahidi.intertwiningIntegrand` in the
original tensor order.
