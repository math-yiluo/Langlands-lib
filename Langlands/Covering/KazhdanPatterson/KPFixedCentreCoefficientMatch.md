# Orbital matching of normalized coefficients

Let $C$ be `kpCharacterLiftConstant` for the field, rank, covering degree
$n$ and twist in the character relation. The scalar `kpCoefficientScale`
is $C/n$. It is chosen so that $(C/n)C^{-1}n=1$. The factor $n$ in this
equality is the multiplicity from the scalar roots in the elliptic
character comparison of `KPFixedCentreEllipticAverage`.

`IsKPCharacterLift.orbital_of_coefficients` applies in positive rank over
a nonarchimedean local field of characteristic zero, with primitive roots,
the indicated Hilbert pairing or its inverse, and the prescribed diagonal
restriction of the cocycle. Assume that the ordinary scalar character is
trivial on the $n$th roots of unity and that the two representations are
square-integrable modulo their centres. Fix Haar measure on the covered
central quotient and use its projection on the ordinary one. For normalized
coefficients $f,u$ relative to these measures, the functions $f,(C/n)u$
satisfy `KPHeckeIntegralIdentity` at every $x$ with $x^n$ regular semisimple,
using the twisted star lift of $x$.

Indeed, `KPFixedCentreNormalizedCoefficient` gives the two elliptic averages
and vanishing off the elliptic set on the relevant regular orbits. Multiplying
the genuine function by $C/n$ preserves this vanishing by linearity and
scales its elliptic average by the same factor. The cancellation identity
then gives the hypotheses of `IsKPCharacterLift.orbital_of_averages`.
Finally `IsKPCharacterLift.exists_matchingCoefficients` uses irreducibility
from the lift relation and the Haar property of the projected measure to
choose both normalized coefficients. These functions are on the full groups.
The result does not impose compact support.
