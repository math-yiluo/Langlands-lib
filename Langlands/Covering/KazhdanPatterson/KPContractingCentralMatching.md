# Simultaneous matching on contracting block translates

Let $G=\mathrm{GL}_r(F)$ with $r>0$ over a characteristic-zero nonarchimedean local field containing a primitive $n$th root of unity, $n>0$. Fix the determinant twist of a central cocycle with values in $\mu_n(F)$, its locally split cover, and a Haar measure $\mu$ on $F^\times$. Assume the pairing $H$ is the Hilbert norm residue pairing or its inverse and the twisted cocycle on the diagonal torus is the indicated torus pairing with parameter $c$.

`kpContractingCentralMatching` proves `KPContractingCentralMatchingStatement`. There are a Haar measure $\nu$ on the covering center and an identity neighborhood $U$ in $G$ with the following property.

Let $z$ be a block scalar with distinct square values and suppose $(z^n)^j$ tends to an idempotent $e$ with $z,z^{-1}\in F[e]$. Take a compact subgroup $K\subseteq U$ centralizing $z$, a faithful coefficient character, and a covering Schwartz–Bruhat test $\widetilde f$ supported over conjugates of $Kz^n$ with determinant in $(F^\times)^n$. There is a linear Schwartz–Bruhat test $f$ satisfying both conditions below.

* With $N=|\mu_n(F)|$, the pair $(N^{-1}f,\widetilde f)$ satisfies `PowerTransfer.AveragedMatch`.
* The pair $(f,\widetilde f)$ satisfies `AreKPCentralAverageMatching` for $\mu,\nu$ and every linear central character with open kernel.

This internal extension of simultaneous small-support matching uses `kpContractingPowerDomain` for the choice of $U$. Multiply the anti-genuine projection of the covering test by $N$. Its projected support still lies in the indicated conjugates. At every relevant semisimple root the power has a polynomial root. In even degree the limiting sign and local constancy of the determinant correction give a limit of the twisted star map along regular powers by continuity of the covering power lift. In odd degree use continuity directly. Thus `kpPolynomialDomainTransfer` and `kpMatrixHecke` supply the ordinary orbital identity for this projected test. Dividing by $N$ gives the averaged identity.

For central matching choose $\nu$ by `kpCoefficientScalarMeasure`. In `kpStarOrbitalAverage` the support condition on determinants restricts nonzero central translates to the image of coefficient and scalar power multiplication, by the torus pairing and its radical. The resulting finite sum and scalar integral agree with the linear central average by the twisted star scalar law and compatibility of the two central characters.
