# The rank-two Gauss expansion with the finite Haar masses

The scalar `finiteGaussExpansionConstant` is the index of the Gauss
modulus units times the inverse ideal norm and the product
\(\prod_{v\in S}\mu_v(\mathcal O_v)\). This is the finite scalar in the
calculation behind Kazhdan and Patterson, *Metaplectic forms*,
Theorem II.3.3, p. 134. With the measure normalization in that theorem,
the mass product is \(|D_K|^{-1/2}\).

`finiteWhittakerCoefficient_eq_gaussSeries_of_gaussArgument` proves the
expansion when the argument satisfies the finite conductor condition.
The finite Whittaker expression equals the Gauss sum series times the
finite scalar and the inverse infinite Weyl weight. The measures are
self-dual for the supplied character. The proof uses their mass one
outside \(S\) and keeps their actual masses at the primes in \(S\).

The additive character is trivial on the lattice of order
\(\operatorname{ord}_v(\mathfrak A)+\operatorname{ord}_v(X)\) at each
place in \(S\). The formula `tsum_theta_eq` sums the terms over the
rational power-center quotient, using `relIndex_rationalPowerCenter`
for the index. The lattice mass product in `expansionConstant` becomes
\(N(\mathfrak A)^{-1}\prod_{v\in S}\mu_v(\mathcal O_v)\) times the
inverse infinite Weyl weight. The finite \(L\)-factor of the Gauss sum
series equals the inverse reciprocal Euler product in the Whittaker
expression by `kpGaussFiniteHeckeLFunction_heckeExtension`.
