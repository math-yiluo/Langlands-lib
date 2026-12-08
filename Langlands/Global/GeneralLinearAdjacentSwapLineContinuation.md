# Meromorphic continuation of a spherical block section's adjacent-swap integral

Let \(F\) be a number field with compact additive adele quotient.
For a block section \(\phi\), adjacent blocks \(j,j+1\) and a standard
compact point \(k\), `IsAdjacentSwapLineContinuation` describes a
meromorphic function \(M\) of the difference \(z=s_j-s_{j+1}\).
It requires \(M(z)\) to equal the ordinary adjacent-swap integral
at \(k\) for every block exponent vector \(s\) with
\(\operatorname{Re}(z)\) above one threshold.

`exists_adjacentSwapLineContinuation` assumes the adjacent-swap
unipotent data, sphericity of \(\phi\) outside \(S\) and spectral
presentations \(D,D'\) of the first block and the contragredient
of the second, together with a presentation of the second block
itself. The finite set \(S\) contains the three exceptional sets.
The theorem gives a continuation \(M\) satisfying the predicate.
For every partial pair \(L\)-function \(L\) of \(D,D'\) outside
\(S\), it also gives the meromorphic continuation
\(M(z)/(L(z)/L(z+1))\) of
`adjacentSwapBlockSectionRestrictedIntegral`.

## Proof

The determinant-twisted restriction at \(k\) is a spherical
cuspidal-pair section. The ordinary two-block continuation theorem
applies to that section at the identity. Above the absolute
convergence and Euler-product bounds, its value factors into the
partial scalar times the restricted rectangle integral. The ordinary
adjacent-swap integral has the same factorization above its own
bound. Taking a common right half-plane gives the agreement for all
block exponent vectors there.

The partial scalar agrees with \(L(z)/L(z+1)\) on a right half-plane
on which both \(L\)-values are nonzero. Cancellation gives the
second continuation on the half-plane of agreement. A quotient of
meromorphic functions gives its meromorphy.

## Origin

This combines the ordinary two-block continuation through the
adelic intertwining operator with the adjacent-swap Euler product.
The meromorphic continuation of the adelic operator is Theorem
2.3 (3) of Bernstein and Lapid,
*On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), p. 191
(`bernstein-lapid-2024-meromorphic-continuation-eisenstein`).
The scalar pair factors and their product are from Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22
(1989), §I.1, p. 607 and §II.1, pp. 643–644
(`moeglin-waldspurger-1989-residual-spectrum`).
