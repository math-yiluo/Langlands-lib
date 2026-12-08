# The adjacent-swap Euler product in a half-plane of absolute convergence

Take a block section \(\phi\) over a number field \(F\) with compact additive
adele quotient. Fix a standard compact point \(k\) and adjacent blocks
\(j,j+1\) of sizes \(a,b\). Write \(z=s_j-s_{j+1}\) for the corresponding
difference of the block exponents.
`adjacentSwapBlockSectionRestrictedIntegral` integrates
`adjacentSwapBlockSectionKernel` at \(k\) and parameter \(z\) on the
\(b\times a\) adelic matrices integral at every finite place outside \(S\).
The measure is `rectangleMeasure F b a`.

`exists_integrable_adjacentSwapBlockSectionKernel` gives a right half-plane
in \(z\) in which the kernel is integrable over the full adelic matrix
rectangle. The two-block section predicate for the normalized restriction
comes from `adjacentSwapTwistedRestriction_isSection`. The result then
evaluates `exists_integrable_blockSwapTwistedKernel` at the two-block
identity.

`intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_in_halfPlane`
takes the unipotent subgroup data of the adjacent swap and the sphericity
of \(\phi\) outside \(S\). It uses spectral presentations \(D,D'\) of the
first block and the contragredient of the second, and a presentation of the
second block. All three exceptional sets are contained in \(S\).
There is a real \(\sigma\) such that whenever \(\operatorname{Re}(z)>\sigma\)
the full kernel is integrable and the adjacent-swap intertwining integral
at \(k\) equals
\[
\operatorname{partialBlockSwapScalar}(D,D';z)
\operatorname{adjacentSwapBlockSectionRestrictedIntegral}(\phi,k,S;z).
\]
The scalar is the ratio of the partial pair Euler products at \(z\) and
\(z+1\).

## Proof

Take the maximum of the absolute convergence bound and the bound in
`intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_of_isBlockSection`.
Above this maximum the first result supplies the integrable-kernel
hypothesis of the second. Unfolding the restricted integral gives the
factorization with the same rectangle measure.

## Origin

The global normalization by products of pair factors occurs in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22
(1989), §II.1, pp. 643–644 (`moeglin-waldspurger-1989-residual-spectrum`).
The result here uses the partial Euler-product formula of
`GeneralLinearAdjacentSwapSectionEulerProduct` together with the explicit
right-half-plane convergence of `GeneralLinearResidualBlockSwapConvergence`.
