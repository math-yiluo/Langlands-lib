# Reduction of the Kazhdan–Patterson continuation to zero-sum parameters

`BorelZeroSumParameters` is the kernel of the sum of the Borel
exponents. `borelZeroSumProjection` subtracts their mean
\(m(\nu)=r^{-1}\sum_i\nu_i\); for \(r=0\) the parameter space is a
point and the mean is zero. Coordinate permutation preserves the
mean and commutes with the projection.

`KPEisensteinZeroSumContinuationProperties` formulates the defining
sum and integral comparisons, scalar meromorphy on a common regular
domain, section membership and Weyl equations on this kernel.
`kpEisensteinContinuationProperties_of_zeroSum` proves that these
properties imply `KPEisensteinContinuationProperties` on all of
\(\mathbb C^r\). The complete exponent vector is its zero-sum
projection plus the common shift by its mean. The gaps defining the
dominant chamber are unchanged. The Eisenstein value is multiplied
by the determinant twist with exponent \(m(\nu)\), and the
normalized intertwining operator is pulled back along the
projection. The identities for the defining sum and integral give
the chamber comparisons. Weyl invariance of the mean and
equivariance of the projection give both Weyl equations.

The regular domain is the preimage of the zero-sum regular domain
under the surjective continuous linear projection. The projection is
open. The preimage of each connected neighborhood in a local
meromorphic presentation is the continuous image of its product
with \(\mathbb C\), by addition of a common exponent. A denominator
that is nonzero at some point remains nonzero at a preimage of that
point. Pullback thus gives meromorphy, and the entire determinant
scalar preserves it for the Eisenstein value.

The zero-sum hypothesis uses the parameter space of Kazhdan and
Patterson, *Metaplectic forms*, §II.1, printed p. 108. The extension
to the full parameter space is derived from the determinant
identities in `GenuineBorelDeterminantTwist`.
[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/)
