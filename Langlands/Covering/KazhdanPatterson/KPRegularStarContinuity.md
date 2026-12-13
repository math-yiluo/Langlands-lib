# Continuity of the corrected star map on regular powers

`KPRegularStarContinuityStatement` asserts that over a characteristic-zero nonarchimedean local field, `kpTwistedStarMap` is continuous at each $x$ for which $x^n$ is regular semisimple. The exponent is nonzero in the field. The assertion allows any cocycle, bimultiplicative pairing and determinant-twist parameter, with the topology of a local splitting on the resulting extension.

## Proof

For even degree, `kpStarSign_eventually` uses the torus given by the centralizer of $x$. The ordinary Weyl orbit map on the product of the quotient and the regular torus points is open. At the identity coset and the point $x$, `kpStarSignCommuting` gives local constancy in the torus variable. Conjugation invariance removes the quotient variable. Openness then gives local constancy in the ambient group.

`kpDeterminantStarCorrection_eventually` uses that for nearby matrices the ratio of determinants is an $n$-th power, by openness of the power map at one. Both arguments of the pairing are insensitive to this change since the coefficient group is killed by $n$. Thus in even degree the corrected map agrees near $x$ with a constant multiple of the continuous power lift. In odd degree `continuous_kpTwistedStarMap_of_odd` gives continuity directly.

## Application to matching

`kpRegularStarPullbackTest` supplies this continuity to `kpStarPullbackTest` in all positive degrees. In positive rank assume the field contains a primitive $n$-th root of unity, the pairing is the Hilbert symbol or its inverse, the diagonal torus formula holds, and the central measures use Borel spaces. For any Haar measure on field units there is a Haar measure on the covering centre for which the explicit `kpStarPullback` sends covering Schwartz–Bruhat functions supported over regular semisimple matrices with determinant an $n$-th power to linear Schwartz–Bruhat functions. These match for central averages with every open-kernel linear central character and the chosen faithful coefficient character.
