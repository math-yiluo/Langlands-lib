# Centralizers of lifted integral diagonal groups at tame places

The tame inducing subgroup of the diagonal torus has a product
decomposition into scalar-power tuples and integral unit tuples. This
follows by factoring the scalar and each coordinate in the definition
of `kpTameDiagonalSubgroup`.

The scalar-power condition for a tuple \(p\) asks for a common scalar
\(\delta\) such that each \(p_i/\delta\) is an \(n\)-th power and
\(\delta^{r-1+2rc}\) is an \(n\)-th power. In the factorization of a tame
tuple one can take \(\delta=b^{n/\gcd(n,r-1+2rc)}\), where \(b\) is the
power factor of the original scalar. The exponent condition follows from
divisibility by the greatest common divisor.

`kpLocalPowerCenterPreimage` pulls the scalar-power subgroup back along
the local projection after mapping the tuples into the diagonal torus.
`WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes` shows that,
at a finite place where \(|n|_v=1\), every covered torus element \(x\)
commuting with the lifted integral diagonal group can be written \(x=zk\).
Here \(z\) lies in the local power-center preimage and \(k\) lies in the
intersection of the lifted level with the covered torus. The coefficient
hypothesis identifies the local Steinberg defects with the inverse of
the Kazhdan–Patterson pairing.

The proof transports commutation to the normalized Bruhat extension
using an equivalence preserving projection. On diagonal matrices the
commutator is the ratio of the two diagonal cocycle values. The finite
place equivalence on roots of unity identifies this ratio with the
commutator pairing for the inverse local arithmetic Hilbert symbol.

A tuple orthogonal to the integral units is orthogonal to the tame
inducing subgroup, since scalar-power tuples lie in the radical.
`kp_tame_diagonal_maximal_isotropic` and the torus cover criterion then
place the tuple in the tame subgroup. The integral unit factor has a lift
in the lifted level because its diagonal matrix and inverse are both
integral. Taking this lift for \(k\) makes the projection of \(xk^{-1}\)
the scalar-power factor.

## Source

The centralizer inclusion is a consequence of Kazhdan and Patterson,
*Metaplectic forms*, Proposition 0.3.1, pp. 55–56, and the tame subgroups
of §I.1, p. 59. [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
