# The rank-two root line

In the application of Kazhdan and Patterson's Corollary II.2.4 to Theorem II.3.1
(*Metaplectic forms*, pp. 121–122 and 130–131), the root parameter is
\(\ell(\nu)=\nu_0-\nu_1\). Its trace-zero section is
\(z\mapsto z(1/2,-1/2)\). The kernel of \(\ell\) consists of the common shifts.
At the identity the determinant twist of the Eisenstein Whittaker coefficient
is one. For the complex open-cell families, the Jacquet integrals and the
normalizing factors are invariant under the same shifts.

`exists_kpRankTwoFiniteWhittakerLine` takes the factorization on a dense open
subset of the finite expression's holomorphy domain and a normalized limit
on the full domain. The product of the coordinate Jacquet evaluations is
entire on the line. Its nonzero value at zero ensures that its nonzero locus
meets every right half-plane. On the patch over that locus in a sufficiently
rightward half-plane, the complex normalizing factors also have no zeros.
Cancelling the common archimedean product in the factorization gives kernel
invariance there. Normal-form restriction then gives the factored identity
at the root parameters of the dense open set. The normalized limit descends
to the punctured line with the same value.
