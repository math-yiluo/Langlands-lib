# Lattice parameters for spherical vectors

The half modulus in `KPSphericalHeckeTransferStatement` determines the character
`latticeModulus` of the exponent lattice. With $q$ the residue cardinality,
$n$ the power in the model and $D(b)=\sum_{i<j}(b_i-b_j)$, the character is
$$
\mu(b)=(\sqrt q)^{-nD(b)}.
$$
Additivity of $D$ proves multiplicativity, and $D$ vanishes on scalar tuples.
For dominant $b$ and a uniformizer of order one, `latticeModulus_dominant`
identifies this expression with the Cartan factor by comparing squares of
nonnegative reals using `kpDiagonalHalfModulus_sq_pow`.
Thus the initial average for the character $z\mu$ is $z(b)$ by
`congruenceAverage_one` and cancellation of the nonzero Cartan factor.

The adjacent transposition $s$ of $i,j=i+1$ satisfies
$\mu(sb)=\mu(b)q^{n(b_i-b_j)}$, and $\mu(e_i-e_j)=q^{-n}$.
The proof computes the degree of a single coordinate from `degree_eq` by
counting the tails containing that coordinate. The swap then adds two
single-coordinate corrections. These identities express the effect of
normalization on a simple root in the spherical calculation of
Kazhdan–Patterson (1986), Proposition 3.6.
