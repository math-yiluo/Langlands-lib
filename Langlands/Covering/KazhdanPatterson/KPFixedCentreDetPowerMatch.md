# Orbital matching on determinant powers and central averages

`HasKPDetPowerTransfer` asks for a normalized orbital match at every regular power for each anti-genuine covering test supported over matrices with determinant an $n$th power. The base is a nonarchimedean local field, the cover uses the cocycle and determinant twist in the arguments, and the test may have singular support points.

## An arithmetic sufficient condition

In characteristic zero, assume positive rank $r$, a primitive $n$th root of unity and coprimality of $n$ with every integer in $[2,r]$. `HasKPDetPowerTransfer.of_coprime` proves the property for **every** twist parameter $c$.

The proof follows the matrix passage of `kpMatrixPowerTransfer` with a separate arithmetic parameter. The algebra result `kpCoverPowerTransfer` takes the covering cocycle and lifted power map independently of the parameter in `KPMezoAssumptionOne`. Take that arithmetic parameter to be zero. Its two coprimalities for $i$ reduce to coprimality with $i$ and $i-1$. The second follows from the first at the previous index or from $i-1=1$. The cocycle and star map retain the actual twist $c$. For rank at least two the degree is odd, giving continuity of the star map. At rank one every power is regular, so regular continuity suffices. Conjugation equivariance and the matrix comparison of normalized orbital integrals finish the proof.

## Central averages

`HasKPDetPowerTransfer.central` assumes characteristic zero, a primitive root, the Hilbert pairing or its inverse, and the diagonal cocycle formula. For a given scalar Haar measure it chooses a covered central Haar measure independent of the coefficient character and test. Given the transfer property for that coefficient character, every test $u$ supported on determinant powers has an ordinary test $f$ satisfying central matching for all ordinary characters with open kernel and all compatible covered characters. Also $f/N$ and $u$ satisfy `PowerTransfer.AveragedMatch`, with $N$ the cardinality of the root group.

As in `kpSmallCentralMatching`, apply orbital transfer to $N$ times the anti-genuine projection of $u$. Its determinant support is unchanged in the sense that it still lies over determinant powers. Pull the central integral back to the product of the coefficient group and scalar powers via `kpCoefficientScalarMeasure`. Outside that image the determinant condition forces vanishing. The star scalar law, the compatible character identities and `kpStarOrbitalAverage` yield the central match. The argument for central averages uses no rank coprimality once transfer is given.
